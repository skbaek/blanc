import Blanc.Lift.SpineContext
import Blanc.Composition.Uniswap.V4.Usdc.V2Signer

/-! # Time and replay checks leave the V2 authorization arguments in place

After the validity interval and replay checks the caller can still read
the original arguments and encode a digest at the initial free pointer. -/

namespace Blanc.V4.Usdc.Authorization.Grant

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.Usdc.ImplV2

variable {F x y : Frame.Run.Node} {m : Memory} {a b d e ret : U256} {rest : List U256}

def Ready (rest : List U256) (z : Frame.Run.Node) : Prop :=
  z.start.state.stack = rest ∧ ∃ n, z.start.state.memory.ByteEq n ∧ n.wordAt 64 = 128

private theorem replay {g : SFunc} (got : cert.prog[89]? = some g)
    (hs : SFunc.RunSpine cert x g (some y)) (hst : x.start.state.stack = a :: b :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128) :
    AtReturn (Ready rest) x (some y) := by
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[89]? = some t_4c93_c89 from rfl))
  unfold t_4c93_c89 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false Recover.v2.table (by rfl)).elim) ?_
  intro z _ hs hc hst hm hw
  unfold t_4cd2_c89 at hs
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false Recover.v2.table (by rfl)).elim) ?_
  intro z _ hs hc hst hm hw
  unfold t_4d28_c89 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro z ended _ stack mem _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  refine ⟨stack, _, mem, ?_⟩
  rw [Memory.wordAt_write_disjoint _ _ _ _ (.inl (Nat.le_refl 64)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 32 ≤ 64 by decide)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (Nat.le_refl 64)),
    Memory.wordAt_write_disjoint _ _ _ _ (.inl (show 32 ≤ 64 by decide)), base]

theorem window {g : SFunc} (got : cert.prog[83]? = some g)
    (hs : SFunc.RunSpine cert x g (some y))
    (hst : x.start.state.stack = a :: b :: d :: e :: ret :: rest)
    (hm : x.start.state.memory.ByteEq m) (base : m.wordAt 64 = 128) :
    LocatedReturn F (Ready rest) x (some y) := by
  have : SpineStep (fun n e => LocatedReturn F (Ready rest) n e) :=
    inferInstanceAs (SpineStep (LocatedReturn F (Ready rest)))
  have hc : x.start.context = x.start.context := rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  cases Option.some.inj (got.symm.trans (show cert.prog[83]? = some t_4d9e_c83 from rfl))
  unfold t_4d9e_c83 at hs
  step_spine_all
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.block.timestamp)
    (step_contextRead (op := .timestamp) (cost := Gas.base) (word := fun cx => cx.block.timestamp) rfl)
    hs hc hst hm hw ?_
  intro z hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false Recover.v2.table (by rfl)).elim) ?_
  intro z _ hs hc hst hm hw
  unfold t_4df6_c83 at hs
  step_spine_all
  refine cpsStep_contextWord (by decide) (word := fun cx => cx.block.timestamp)
    (step_contextRead (op := .timestamp) (cost := Gas.base) (word := fun cx => cx.block.timestamp) rfl)
    hs hc hst hm hw ?_
  intro z hs hc hst hm hw
  step_spine_all
  refine cpsStep_branch hs hc hst hm hw (fun _ _ run _ _ _ _ =>
    (run.noRet_some_false Recover.v2.table (by rfl)).elim) ?_
  intro z _ hs hc hst hm hw
  unfold t_4e4e_c83 at hs
  step_spine_all
  refine LocatedReturn.callMemory hs hc hst hm hw ?_
  intro g inner resumed got run _ stack mem _ _ hs hc
  obtain ⟨hst, n, hm, ptr⟩ := replay got run stack mem base resumed rfl
  have hw : resumed.start.state.world = resumed.start.state.world := rfl
  unfold t_4e58_c83 at hs
  step_spine_all
  refine cpsStep_ret hs hc hst hm hw ?_
  intro z ended _ stack mem _ _ node eq
  cases Option.some.inj (ended.symm.trans eq)
  exact ⟨stack, n, mem, ptr⟩

end Blanc.V4.Usdc.Authorization.Grant
