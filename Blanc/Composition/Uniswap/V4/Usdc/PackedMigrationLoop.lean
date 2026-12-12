import Blanc.Lift.DispatchSuffix
import Blanc.Composition.Uniswap.V4.Usdc.PackedMigrationWrites

/-! # V2.2 blacklist migration loop

The recursive jump returns with at least six stack words. The remaining
execution spine strictly shortens, including across the setter call. -/

namespace Blanc.V4.Usdc.Packed.MoveFlags

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.BinaryDispatch Blanc.Lift.Usdc.Impl

variable {x : Frame.Run.Node} {e : Option Frame.Run.Node} {o : SpineOrigin}

private theorem quiet : entriesNoSStore cert.prog (List.replicate cert.prog.length false) = true :=
  by decide +kernel

private theorem six {xs : List U256} (depth : 6 ≤ xs.length) :
    ∃ a b c d i j rest, xs = a :: b :: c :: d :: i :: j :: rest := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨i, _ | ⟨j, rest⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at depth <;> try omega
  exact ⟨_, _, _, _, _, _, _, rfl⟩

private def Again (o : SpineOrigin) (e : Option Frame.Run.Node) : Prop :=
  ∀ y, SFunc.RunPrefix cert y t_255a_c101 e → 6 ≤ y.start.state.stack.length →
    LocatedStores o Safe y e

private theorem clear (ih : Again o e) (hs : SFunc.RunPrefix cert x t_262b_c101 e)
    (depth : 6 ≤ x.start.state.stack.length) : LocatedStores o Safe x e := by
  obtain ⟨a, b, c, d, i, j, rest, hst⟩ := six depth
  have : SpineStep (fun n e => LocatedStores o Safe n e) := inferInstanceAs (SpineStep (LocatedStores o Safe))
  have : SpineCut (fun n e => LocatedStores o Safe n e) := inferInstanceAs (SpineCut (LocatedStores o Safe))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_262b_c101 at hs
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ _ => .quiet quiet run rfl) ?_
  intro y _ hs hc hst hm hw
  unfold t_263b_c101 at hs
  repeat step_spine_input
  intro loc
  refine StoresToReturn.storeStackNext hs hst ?_ ?_
  · intro _ key value
    exact maskedStore hc hw key value
  intro _ _ _ z next hs hst
  suffices walk : LocatedStores o Safe z e from walk (loc.next next)
  have hc : z.start.context = z.start.context := rfl
  have hm : z.start.state.memory.ByteEq z.start.state.memory := fun _ => rfl
  have hw : z.start.state.world = z.start.state.world := rfl
  step_spine_all
  refine cpsPre_jump (show cert.prog[101]? = some t_255a_c101 from rfl) hs hc hst hm hw ?_
  intro nx run _ stack _ _
  exact ih _ run (by rw [stack]; simp only [List.length_cons]; omega)

private theorem move (ih : Again o e) (hs : SFunc.RunPrefix cert x t_2563_c101 e)
    (depth : 6 ≤ x.start.state.stack.length) (after : ∀ mid, e = some mid → SpineSStoreP mid Safe) :
    LocatedStores o Safe x e := by
  obtain ⟨a, b, c, d, i, j, rest, hst⟩ := six depth
  have : SpineStep (fun n e => LocatedStores o Safe n e) := inferInstanceAs (SpineStep (LocatedStores o Safe))
  have : SpineCut (fun n e => LocatedStores o Safe n e) := inferInstanceAs (SpineCut (LocatedStores o Safe))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_2563_c101 at hs
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ _ => .quiet quiet run rfl) ?_
  intro y _ hs hc hst hm hw
  unfold t_2572_c101 at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ _ => .quiet quiet run rfl) ?_
  intro y _ hs hc hst hm hw
  unfold t_25fa_c101 at hs
  repeat step_spine_input
  refine cpsPre_branch hs hc hst hm hw (fun _ _ run _ _ _ _ _ => .quiet quiet run rfl) ?_
  intro y _ hs hc hst hm hw
  unfold t_2609_c101 at hs
  repeat step_spine_input
  refine callSuffix (g := t_4224_c86) (n := 6) rfl ?_ hs hst ?_ ?_
  · intro entry got
    have known : cert.entries[86]? = some ⟨0x4224, [.unk, .ret], 0⟩ := rfl
    cases Option.some.inj (got.symm.trans known)
    simp only [List.length_cons, List.length_nil]
    omega
  · intro _ _ run stack
    exact set run stack
  · intro y run size loc
    exact clear ih run size loc after

private theorem finish (hs : SFunc.RunPrefix cert x t_2698_c101 e)
    (depth : 6 ≤ x.start.state.stack.length) (after : ∀ mid, e = some mid → SpineSStoreP mid Safe) :
    LocatedStores o Safe x e := by
  obtain ⟨a, b, c, d, i, j, rest, hst⟩ := six depth
  have : SpineStep (fun n e => LocatedStores o Safe n e) := inferInstanceAs (SpineStep (LocatedStores o Safe))
  have : SpineCut (fun n e => LocatedStores o Safe n e) := inferInstanceAs (SpineCut (LocatedStores o Safe))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_2698_c101 at hs
  step_spine_all
  refine cpsPre_contextWord (by decide) (word := fun c => c.recipient.toU256) step_address hs hc hst hm hw ?_
  intro nx hs hc hst hm hw
  step_spine_all
  refine callSuffix (g := t_4224_c86) (n := 5) rfl ?_ hs hst ?_ ?_
  · intro entry got
    have known : cert.entries[86]? = some ⟨0x4224, [.unk, .ret], 0⟩ := rfl
    cases Option.some.inj (got.symm.trans known)
    simp only [List.length_cons, List.length_nil]
    omega
  · intro _ _ run stack
    exact set run stack
  · intro y run size _
    rcases stack : y.start.state.stack with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;>
      rw [stack] at size <;> simp only [List.length_cons, List.length_nil] at size <;> try omega
    exact finalWrites run stack after

private def test : SFunc := match t_255a_c101 with
  | .dest f => f
  | f => f

private theorem iteration (ih : Again o e) (hs : SFunc.RunPrefix cert x test e)
    (depth : 6 ≤ x.start.state.stack.length) (after : ∀ mid, e = some mid → SpineSStoreP mid Safe) :
    LocatedStores o Safe x e := by
  obtain ⟨a, b, c, d, i, j, rest, hst⟩ := six depth
  have : SpineStep (fun n e => LocatedStores o Safe n e) := inferInstanceAs (SpineStep (LocatedStores o Safe))
  have : SpineCut (fun n e => LocatedStores o Safe n e) := inferInstanceAs (SpineCut (LocatedStores o Safe))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold test at hs
  step_spine_all
  refine cpsPre_branch hs hc hst hm hw ?_ ?_
  · intro y _ run _ stack _ _
    exact move ih run (by rw [stack]; simp only [List.length_cons]; omega) after
  · intro y _ run _ stack _ _
    exact finish run (by rw [stack]; simp only [List.length_cons]; omega) after

private theorem loop (fuel : Nat) (hs : SFunc.RunPrefix cert x t_255a_c101 e)
    (depth : 6 ≤ x.start.state.stack.length) (limit : (Frame.Run.spine x.run).length < fuel) :
    StoresToReturn Safe x e := by
  induction fuel generalizing x with
  | zero => omega
  | succ fuel ih =>
    change SFunc.RunPrefix cert x (.dest test) e at hs
    cases hs with
    | cut hop last => exact SpineCut.cut hop rfl (by intro h; cases h) last
    | dest hop next burn tail =>
      rename_i root
      refine SpineStep.step hop rfl (by intro h; cases h) next ?_
      rw [spine_of_parentNext_some next, List.length_cons] at limit
      intro after
      have again : Again ⟨some root⟩ e := by
        intro y run size loc
        have shorter := (loc root rfl).length_le
        exact ih run size (by omega)
      exact iteration again tail (by rw [burn.stack_eq]; exact depth) after
        (fun _ he => by cases Option.some.inj he; exact List.suffix_rfl) after

theorem suffix (hs : SFunc.RunPrefix cert x t_2556_c55 e)
    (depth : 6 ≤ x.start.state.stack.length)
    (returned : ∀ mid, e = some mid → SFunc.RunPrefix cert mid (.dest (.last .stop)) none) :
    SpineSStoreP x Safe := by
  suffices walk : StoresToReturn Safe x e from
    walk fun mid eq => (StoresToReturn.quiet quiet (returned mid eq) rfl).done
  obtain ⟨a, b, c, d, i, j, rest, hst⟩ := six depth
  have : SpineStep (fun n e => StoresToReturn Safe n e) := inferInstanceAs (SpineStep (StoresToReturn Safe))
  have : SpineCut (fun n e => StoresToReturn Safe n e) := inferInstanceAs (SpineCut (StoresToReturn Safe))
  have hc : x.start.context = x.start.context := rfl
  have hm : x.start.state.memory.ByteEq x.start.state.memory := fun _ => rfl
  have hw : x.start.state.world = x.start.state.world := rfl
  unfold t_2556_c55 at hs
  iterate 3 step_spine
  exact loop _ hs (by rw [hst]; simp only [List.length_cons]; omega) (Nat.lt_succ_self _)

end Blanc.V4.Usdc.Packed.MoveFlags
