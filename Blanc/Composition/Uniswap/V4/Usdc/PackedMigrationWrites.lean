import Blanc.Lift.StorePrefixStack
import Blanc.Composition.Uniswap.V4.Usdc.PackedFlag

/-! # Individual stores in the USDC V2.2 blacklist migration

The setter is called with the high bit enabled. Old blacklist entries
are masked in place. Only the version update needs a separate slot. -/

namespace Blanc.V4.Usdc.Packed.MoveFlags

open Jaune Blanc.Chain Blanc.Lift Blanc.V4.Headline V1Walk
open Blanc.Lift.Usdc.Impl

def Safe (x : Frame.Run.Node) : Prop :=
  (SStoreKey x).toNat = 18 ∨ (SStoreVal x).toNat % 2 ^ 255 ≤
    ((x.start.state.world.state.get x.start.context.recipient).storage.get (SStoreKey x)).toNat % 2 ^ 255

variable {x : Frame.Run.Node} {e : Option Frame.Run.Node}
  {arg ret : U256} {rest : List U256}

theorem maskedStore {k mask : U256} {ctx : CallContext} {w : World}
    (hc : x.start.context = ctx) (hw : x.start.state.world = w)
    (key : SStoreKey x = k)
    (value : SStoreVal x = mask &&& (w.state.get ctx.recipient).storage.get k) : Safe x := by
  right
  rw [value, hc, hw, key]
  change (U256.and _ _).toNat % 2 ^ 255 ≤ _
  rw [U256.toNat_and, Nat.and_mod_two_pow]
  exact Nat.and_le_right

private theorem enabled (hs : SFunc.RunPrefix cert x t_4cc7_c109 e)
    (hst : x.start.state.stack = 1 :: arg :: ret :: rest) : StoresToReturn Safe x e := by
  have : SpineStep (fun n e => StoresToReturn Safe n e) := inferInstanceAs (SpineStep (StoresToReturn Safe))
  have : SpineCut (fun n e => StoresToReturn Safe n e) := inferInstanceAs (SpineCut (StoresToReturn Safe))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_4cc7_c109 at hs
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw (fun _ bad => absurd bad (by decide)) ?_
  intro y _ hs hc hst hm hw
  unfold t_4cda_c109 at hs
  step_spine_all
  refine StoresToReturn.storeStack hs hst ?_ ?_
  · intro key value
    right
    rw [key, value, hc, hw]
    have pair (m : Memory) (a : U256) :
        (((m.write (Bytes.toU256 [0]).toNat a.toBytes).write (Bytes.toU256 [32]).toNat
          (Bytes.toU256 [9]).toBytes).read (Bytes.toU256 [0]).toNat (Bytes.toU256 [64]).toNat).1 =
        a.toBytes ++ (9 : U256).toBytes := readMapping m a 9
    rw [pair, pair]
    exact le_of_eq (highBit _)
  intro z hs hst
  exact StoresToReturn.quiet (mask := List.replicate cert.prog.length false)
    (by decide +kernel) hs rfl

theorem set (hs : SFunc.RunPrefix cert x t_4224_c86 e)
    (hst : x.start.state.stack = arg :: rest) : StoresToReturn Safe x e := by
  have : SpineStep (fun n e => StoresToReturn Safe n e) := inferInstanceAs (SpineStep (StoresToReturn Safe))
  have : SpineCut (fun n e => StoresToReturn Safe n e) := inferInstanceAs (SpineCut (StoresToReturn Safe))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_4224_c86 at hs
  step_spine_all
  refine StoresToReturn.callStack (g := t_4cc7_c109) rfl hs hst ?_ ?_
  · intro _ _ run input _ _
    exact enabled run input
  · intro _ run
    exact StoresToReturn.quiet (mask := List.replicate cert.prog.length false)
      (by decide +kernel) run rfl

theorem finalWrites {a b c d : U256} (hs : SFunc.RunPrefix cert x t_26a2_c101 e)
    (hst : x.start.state.stack = a :: b :: c :: d :: rest) : StoresToReturn Safe x e := by
  have : SpineStep (fun n e => StoresToReturn Safe n e) := inferInstanceAs (SpineStep (StoresToReturn Safe))
  have : SpineCut (fun n e => StoresToReturn Safe n e) := inferInstanceAs (SpineCut (StoresToReturn Safe))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_26a2_c101 at hs
  step_spine_all
  refine cpsPre_contextWord (by decide) (word := fun c => c.recipient.toU256) step_address hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine StoresToReturn.storeStack hs hst ?_ ?_
  · intro key value
    exact maskedStore hc hw key value
  intro z hs hst
  have hc : z.start.context = z.start.context := rfl
  have hm : z.start.state.memory.ByteEq z.start.state.memory := fun _ => rfl
  have hw : z.start.state.world = z.start.state.world := rfl
  step_spine_all
  refine StoresToReturn.storeStack hs hst ?_ ?_
  · intro key _
    exact .inl (by rw [key]; rfl)
  · intro _ run _
    exact StoresToReturn.quiet (mask := List.replicate cert.prog.length false)
      (by decide +kernel) run rfl

end Blanc.V4.Usdc.Packed.MoveFlags
