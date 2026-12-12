import Blanc.Lift.UniswapV4.PoolManager.SyncSettleSlice
import Blanc.Lift.UniswapV4.PositionManager.SubscribeKit
import Blanc.Composition.Lift.UniswapV4.PositionManager.PermitKit
import Blanc.Chain.CodePersists
import Blanc.Composition.Uniswap.V4.Usdc.V2Signer

/-! # The V2.2 signature library's recovery path

The library returns the comparison as a Boolean to its caller. A
nonzero answer on this path requires an empty code-size word. In
the historical window it also requires recovery of the supplied address. -/

namespace Blanc.V4.Usdc.Authorization.Signature

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline SolcRecovery
open Blanc.Lift.Usdc.Lib
open Blanc.Lift.UniswapV4.PoolManager (mask160 mask160_and_toAddress_toU256)

def Accepted (F : Frame.Run.Node) (a : Address) : Prop :=
  ((F.start.state.world.state.getCode a).size.toU256 = 0 ∧
    (UsdcForkScope F.start.context.block.fork → RecoveredTo F a)) ∨ Approved1271 F a

/-- Returning false is safe either above the pointer word or with an
empty word at byte zero, where a cleared pointer would send the return. -/
def Safe (m : Memory) : Prop := 96 ≤ (m.wordAt 64).toNat ∨ m.wordAt 0 = 0

theorem Safe.of_eq {m n : Memory} (h : Safe m) (same : n.ByteEq m) : Safe n := by
  unfold Safe
  rw [Memory.wordAt_eq_of_agreeOn (same.agreeOn 64 (64 + 32)),
    Memory.wordAt_eq_of_agreeOn (same.agreeOn 0 (0 + 32))]
  exact h

def Answer (F : Frame.Run.Node) (a : Address) (rest : List U256) (y : Frame.Run.Node) : Prop :=
  ∃ flag, y.start.state.stack = flag :: rest ∧ Safe y.start.state.memory ∧
    (flag ≠ 0 → Accepted F a)

variable {F x y : Frame.Run.Node} {ctx : CallContext} {m : Memory}
  {z p digest raw ret value : U256} {rest : List U256}

theorem finish (hs : SFunc.RunSpine cert x t_0172_c1 (some y))
    (hst : x.start.state.stack = value :: p :: digest :: raw :: ret :: rest)
    (safe : Safe x.start.state.memory) (valid : value ≠ 0 → Accepted F raw.toAddress) :
    LocatedReturn F (Answer F raw.toAddress rest) x (some y) := by
  have : SpineStep (fun n e => LocatedReturn F (Answer F raw.toAddress rest) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (Answer F raw.toAddress rest)))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_0172_c1 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ stack memory _ _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  exact ⟨value, stack, safe.of_eq memory, valid⟩

theorem unpack {g : SFunc} (scope : UsdcForkScope ctx.block.fork)
    (legacy : ctx.block.rules.stateGas = none) (asUsdc : RunsAs usdc ctx = true)
    (got : cert.prog[9]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = ctx) (hst : x.start.state.stack = p :: digest :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (room : Room (m.wordAt 64)) :
    LocatedReturn F (Recover.ReadySigner F rest) x (some y) := by
  have : SpineStep (fun n e => LocatedReturn F (Recover.ReadySigner F rest) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (Recover.ReadySigner F rest)))
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[9]? = some t_017f_c9 from rfl))
  unfold t_017f_c9 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false Recover.library.table rfl).elim) ?_
  intro a _ hs hc hst hm hw
  unfold t_01db_c9 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro inner start b found run context stack memory _ loc hs hc
  obtain ⟨⟨signer, hst, witness⟩, safe⟩ := Recover.library.result scope legacy asUsdc found run
    context stack memory room (F := F) loc b rfl
  have hm : b.start.state.memory.ByteEq b.start.state.memory := fun _ => rfl
  have hw : b.start.state.world = b.start.state.world := rfl
  unfold t_01f9_c9 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro r ended _ stack memory _ _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  refine ⟨⟨signer, stack, witness⟩, ?_⟩
  rw [Memory.wordAt_eq_of_agreeOn (memory.agreeOn _ _)]
  exact safe

theorem recoverPath (empty : (F.start.state.world.state.getCode raw.toAddress).size.toU256 = 0)
    (scope : UsdcForkScope ctx.block.fork)
    (legacy : ctx.block.rules.stateGas = none) (asUsdc : RunsAs usdc ctx = true)
    (hs : SFunc.RunSpine cert x t_0126_c6 (some y))
    (hc : x.start.context = ctx)
    (hst : x.start.state.stack = z :: p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (room : Room (m.wordAt 64)) :
    LocatedReturn F (Answer F raw.toAddress rest) x (some y) := by
  have : SpineStep (fun n e => LocatedReturn F (Answer F raw.toAddress rest) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (Answer F raw.toAddress rest)))
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_0126_c6 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro inner start b found run context stack memory _ loc hs hc
  obtain ⟨⟨signer, hst, witness⟩, safe⟩ := unpack scope legacy asUsdc found run context stack memory room
    (F := F) loc b rfl
  have hm : b.start.state.memory.ByteEq b.start.state.memory := fun _ => rfl
  have hw : b.start.state.world = b.start.state.world := rfl
  unfold t_0146_c6 at hs
  step_spine_all
  refine cpsStep_jump (show cert.prog[1]? = some t_0172_c1 from rfl) hs hc hst hm hw ?_
  intro n hs _ hst mem _
  refine finish hs hst (Safe.of_eq (.inl safe) mem) ?_
  intro yes
  have same := U256.eqCheck_ne_zero_iff.mp yes
  change mask160 &&& signer.toU256 = mask160 &&& raw at same
  rw [WordBits.U256.and_comm mask160, WordBits.U256.and_comm mask160,
    mask160_and_toAddress_toU256, toAddress_toU256, mask160_and_toAddress_toU256] at same
  have eq := congrArg U256.toAddress same
  rw [toAddress_toU256, toAddress_toU256] at eq
  exact .inl ⟨empty, fun _ => eq ▸ witness⟩

private theorem codeCheck {g : SFunc}
    (got : cert.prog[8]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hst : x.start.state.stack = raw :: ret :: rest) (hm : x.start.state.memory.ByteEq m) :
    AtReturn (fun z => ∃ flag, z.start.state.stack = flag :: rest ∧
      z.start.state.memory.ByteEq m ∧
        (flag = 0 → (x.start.state.world.state.getCode raw.toAddress).size.toU256 = 0)) x (some y) := by
  cases Option.some.inj (got.symm.trans (show cert.prog[8]? = some t_0179_c8 from rfl))
  unfold t_0179_c8 at hs
  cases hs with
  | dest _ _ burn tail =>
    rw [← burn.stack_eq] at hst
    cases tail with
    | @next _ nx _ _ _ _ run _ _ hs =>
      obtain ⟨hst, keep, _⟩ :=
        UniswapV4.PositionManager.PermitWalk.step_extcodesize_eq hst run
      rw [burn.world_eq] at hst
      have hc : nx.start.context = nx.start.context := rfl
      have hm : nx.start.state.memory.ByteEq m := by rw [keep, burn.memory_eq]; exact hm
      have hw : nx.start.state.world = nx.start.state.world := rfl
      change AtReturn (fun z => ∃ flag, z.start.state.stack = flag :: rest ∧
        z.start.state.memory.ByteEq m ∧
        (flag = 0 → (x.start.state.world.state.getCode raw.toAddress).size.toU256 = 0)) nx (some y)
      step_spine_all
      refine cpsStep_ret hs hc hst hm hw ?_
      intro r ended _ stack mem _ node eq
      cases Option.some.inj (ended.symm.trans eq)
      exact ⟨_, stack, mem, fun zero =>
        U256.eqCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp zero)⟩

/-- The two branches of the library use the same address and signature
buffer. The contract branch delegates to the ERC-1271 encoder. -/
theorem check {g : SFunc}
    (legacy : ctx.block.rules.stateGas = none) (asUsdc : RunsAs usdc ctx = true)
    (got : cert.prog[6]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = ctx) (hst : x.start.state.stack = p :: digest :: raw :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (room : Room (m.wordAt 64))
    (contract : ∀ {a b : Frame.Run.Node} {d : U256} {tail : List U256},
      SFunc.RunSpine cert a t_0203_c10 (some b) → a.start.context = ctx →
      a.start.state.stack = p :: digest :: raw :: d :: tail → a.start.state.memory.ByteEq m →
      LocatedReturn F (Answer F raw.toAddress tail) a (some b)) :
    LocatedReturn F (fun z => Accepted F raw.toAddress ∨ Answer F raw.toAddress rest z) x (some y) := by
  have : SpineStep (fun n e => LocatedReturn F (fun z => Accepted F raw.toAddress ∨ Answer F raw.toAddress rest z) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (fun z => Accepted F raw.toAddress ∨ Answer F raw.toAddress rest z)))
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[6]? = some t_0116_c6 from rfl))
  unfold t_0116_c6 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro inner start b found run entry stack memory _ loc hs hc
  obtain ⟨flag, hst, hm, test⟩ := codeCheck found run stack memory b rfl
  have hw : b.start.state.world = b.start.state.world := rfl
  unfold t_0121_c6 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw ?_ ?_
  · intro n zero run context stack memory _ whereAt q eq
    have mem := (loc F rfl).subset (spine_self_mem start)
    have empty : (F.start.state.world.state.getCode raw.toAddress).size.toU256 = 0 := by
      by_cases size : (F.start.state.world.state.getCode raw.toAddress).size = 0
      · rw [size]; rfl
      have kept := (spine_keep_code F.run size rfl).1 start mem
      rw [← kept]
      exact test zero
    by_cases scope : UsdcForkScope ctx.block.fork
    · exact .inr (recoverPath empty scope legacy asUsdc run context stack memory room whereAt q eq)
    exact .inl (.inl ⟨empty, fun early => (scope (by
      rw [← entry, spine_context F.run start mem]
      exact early)).elim⟩)
  intro n _ hs hc hst hm hw
  unfold t_0164_c6 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro inner start z lookup run context stack memory _ loc hs hc
  cases Option.some.inj (lookup.symm.trans (show cert.prog[10]? = some t_0203_c10 from rfl))
  obtain ⟨result, hst, safe, valid⟩ := contract run context stack memory loc z rfl
  have hm : z.start.state.memory.ByteEq z.start.state.memory := fun _ => rfl
  have hw : z.start.state.world = z.start.state.world := rfl
  unfold t_016f_c6 at hs
  refine cpsStep_dest hs hc hst hm hw ?_
  intro a hs hc hst hm hw
  refine cpsStep_swap hs hc hst rfl hm hw ?_
  intro a hs hc hst hm hw
  refine cpsStep_pop hs hc hst hm hw ?_
  intro a hs _ hst mem _
  exact fun whereAt q eq => .inr (finish hs hst (safe.of_eq mem) valid whereAt q eq)

end Blanc.V4.Usdc.Authorization.Signature
