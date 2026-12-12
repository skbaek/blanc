import Blanc.Composition.Uniswap.V4.Usdc.PackedLedger
import Blanc.Composition.Uniswap.V4.Usdc.V2MintFrame

/-! # USDC V2.2 mint

The amount credited to supply is added to the recipient's packed balance.
The separate minter quota write uses the same code as V2 and V2.1. -/

namespace Blanc.V4.Usdc.Packed

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.V4.Headline
open Blanc.Lift.Usdc.Impl

variable {F x y : Frame.Run.Node} {amount d u : U256} {rest : List U256} {w : World}
    {codes : UsdcCodes} {fork : Fork}

variable {target : Address} {v p quota : U256}

def Mint (F : Frame.Run.Node) (w : World) : Prop :=
  ∃ target post, Supply F target F.start.state.world post ∧
    V1QuotaEffect F F.start.context.caller post w

def IsMinter (F : Frame.Run.Node) : Prop :=
  sload usdc F.start.state.world (hashSlot (mapPre (addrWord F.start.context.caller) 12) 0)
    % 2 ^ 8 ≠ 0

/-- Keep the role test and the exact addition, before the final quota update. -/
def Issued (F : Frame.Run.Node) (target : Address) (amount : U256) (w : World) : Prop :=
  IsMinter F ∧ ∃ mid post balance,
    LocatedWordStore F usdc 11 (sload usdc F.start.state.world 11 + amount.toNat) F.start.state.world mid ∧
    Store F target balance mid post ∧ RawMint.Quota F post w ∧
    (11 ≠ v1BalanceSlot target → balance = usdcToken.balance F.start.state.world target + amount.toNat)

theorem Issued.mint (effect : Issued F target amount w) : Mint F w := by
  obtain ⟨_, mid, post, balance, written, store, quota, added⟩ := effect
  refine ⟨target, post, ⟨mid, _, balance, written.toWordStore, store, ?_⟩, RawMint.Quota.effect quota⟩
  intro diff
  rw [added diff]
  omega

private theorem mintStores {total : U256}
    (hs : SFunc.RunSpine cert x t_21b5_c53 (some y))
    (hc : x.start.context = F.start.context) (asUsdc : F.start.context.recipient = usdc)
    (hst : x.start.state.stack = total :: quota :: u :: v :: p :: amount :: target.toU256 ::
      d :: rest)
    (hw : x.start.state.world = F.start.state.world)
    (role : IsMinter F) (increase : total.toNat = sload usdc F.start.state.world 11 + amount.toNat) :
    LocatedReturn F (fun r => (∃ b, r.start.state.stack = b :: rest) ∧
      Issued F target amount r.start.state.world) x (some y) := by
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_21b5_c53 at hs
  step_spine_all
  refine LocatedReturn.storeAt hs hc hst hm hw (show (Bytes.toU256 [11]).toNat = 11 from rfl) ?_
  intro nx mid hs hc hst hm hw first site
  rw [asUsdc] at first
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run ctx stack world _ hs hc
  obtain ⟨value, hst, hw, loaded⟩ :=
    read got run ((congrArg CallContext.recipient ctx).trans asUsdc) stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_21c9_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run _ stack world _ hs hc
  obtain ⟨more, hst, hw⟩ := v22Arithmetic.add got run stack world
  rw [loaded] at more
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_21cf_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner paid got run ctx stack world loc hs hc
  obtain ⟨hst, second⟩ := write got run ctx asUsdc stack world loc
  have hm : paid.start.state.memory.ByteEq paid.start.state.memory := fun _ => rfl
  have hw : paid.start.state.world = paid.start.state.world := rfl
  unfold t_21d4_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed got run _ stack world _ cont back
  obtain ⟨_, returned, kept⟩ := v22Arithmetic.sub got run stack world
  intro loc last eq
  obtain ⟨out, updated⟩ := RawMint.quotaStore cont back asUsdc returned kept loc last eq
  rw [increase] at first site
  refine ⟨out, role, mid, _, _, ⟨first, _, site⟩, second, updated, ?_⟩
  intro diff
  have same : usdcWord mid target = usdcWord F.start.state.world target :=
    first.other _ (Nat.mod_lt _ (by decide)) (Ne.symm diff)
  have before : usdcToken.balance mid target = usdcToken.balance F.start.state.world target :=
    congrArg (· % 2 ^ 255) same
  rw [before] at more
  omega

theorem mintHandlerResult {g : SFunc} (asUsdc : F.start.context.recipient = usdc)
    (got : cert.prog[53]? = some g) (hs : SFunc.RunSpine cert x g (some y))
    (hc : x.start.context = F.start.context)
    (hst : x.start.state.stack = amount :: target.toU256 :: d :: rest)
    (hw : x.start.state.world = F.start.state.world) (loc : (⟨some F⟩ : SpineOrigin).At x) :
    (∃ result, y.start.state.stack = result :: rest) ∧ Issued F target amount y.start.state.world := by
  have entry : cert.prog[53]? = some t_1ec5_c53 := rfl
  cases Option.some.inj (got.symm.trans entry)
  let Q := fun r : Frame.Run.Node => (∃ flag, r.start.state.stack = flag :: rest) ∧ Issued F target amount r.start.state.world
  suffices h : LocatedReturn F Q x (some y) from h loc y rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  unfold t_1ec5_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_1f52_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx enabled hs hc hst hm hw
  have role : IsMinter F := by
    rw [asUsdc] at enabled
    let caller := F.start.context.caller
    let mem := (x.start.state.memory.write 0 caller.toU256.toBytes).write 32 (12 : U256).toBytes
    change U256.and 255 ((F.start.state.world.state.get usdc).storage.get
      (mem.read 0 64).1.keccak) ≠ 0 at enabled
    have pair : (mem.read 0 64).1 = mapPre (addrWord caller) 12 :=
      readMapping x.start.state.memory caller.toU256 12
    rw [pair] at enabled
    intro zero
    unfold sload at zero
    rw [hashSlot_zero, keccakN, toU256_toNat] at zero
    apply enabled
    apply U256.toNat_inj
    rw [U256.toNat_and, Nat.and_comm, show (255 : U256).toNat = 2 ^ 8 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact zero
  unfold t_1fba_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query load run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_1fc4_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_201a_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ hs hc
  obtain ⟨⟨flag, hst⟩, hw⟩ := query load run stack world
  have hm : resumed.start.state.memory.ByteEq resumed.start.state.memory := fun _ => rfl
  unfold t_2024_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_207a_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_20e6_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_213f_c53 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw
    (fun _ _ run _ _ _ _ => (run.false_of_alwaysHalts (by decide +kernel)).elim) ?_
  intro nx _ hs hc hst hm hw
  unfold t_21a8_c53 at hs
  step_spine_all
  refine LocatedReturn.call hs hc hst hw ?_
  intro g inner resumed load run _ stack world _ cont back
  rw [asUsdc] at stack
  obtain ⟨more, returned, kept⟩ := v22Arithmetic.add load run stack world
  exact mintStores cont back asUsdc returned kept role more

theorem mintHandler (asUsdc : F.start.context.recipient = usdc) :
    BoolFrame.TwoEffect cert 53 F (Mint F) := by
  intro x y g a amount d rest got hs hc hst hw loc
  obtain ⟨stack, issued⟩ := mintHandlerResult asUsdc got hs hc hst hw loc
  exact ⟨stack, issued.mint⟩

theorem mintResult (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x40c10f19)
    (exit : exitWorld? F.exit = some w) :
    Issued F (BoolFrame.account F) (BoolFrame.quantity F) w := by
  let mask := (List.range cert.prog.length).map fun i => [7, 53, 83, 96, 98, 99, 100].contains i
  refine BoolFrame.twoDecoded v22Routes ⟨(0x04, 0x28), (0x08, 0x11), (0x1e, 0xc5), 53⟩
    (mask := mask) frame runtime cert_check selector ?_ (by decide +kernel) (by decide +kernel)
    ?_ exit
  · rfl
  · intro x y g d rest got hs hc hst hw loc
    exact mintHandlerResult (beq_iff_eq.mp frame.runsAs) got hs hc hst hw loc

theorem mint (frame : UsdcFrame codes .v22 fork F)
    (runtime : codes.v22 = Blanc.Lift.Usdc.Impl.code)
    (selector : word F.start.context.calldata = 0x40c10f19)
    (exit : exitWorld? F.exit = some w) : Mint F w :=
  (mintResult frame runtime selector exit).mint

theorem Mint.ledger (effect : Mint F w)
    (apart : ∀ a : Address, UsdcFrameApart F [(mapPre (addrWord a) 9, 0)])
    (covered : BalancesWithin usdcToken F.start.state.world (sload usdc F.start.state.world 11)) :
    BalancesWithin usdcToken w (sload usdc w 11) := by
  obtain ⟨_, _, writes, quota⟩ := effect
  exact quota.ledger (I := .v22) apart (writes.ledger apart covered)

theorem Mint.allowance {owner spender : Address} (effect : Mint F w)
    (apart : UsdcFrameApart F [(mapPre (addrWord owner) 10, 0), (usdcAllowancePre owner spender, 0)]) :
    usdcBook.allowance w owner spender = usdcBook.allowance F.start.state.world owner spender := by
  obtain ⟨_, _, writes, quota⟩ := effect
  exact (quota.allowance apart).trans (writes.allowance apart)

end Blanc.V4.Usdc.Packed
