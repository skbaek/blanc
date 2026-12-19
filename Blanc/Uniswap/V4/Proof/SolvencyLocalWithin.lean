import Blanc.Lift.LocalFrameStorage
import Blanc.Uniswap.V4.Headline.Solvency

/-! # Balance falls along a local execution spine -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

private theorem within_local_from {holder token : Address} {observe : State → Nat}
    {charge : Frame.Run.Node → Option Nat} {data : Bytes} {s : Frame.State}
    (F : Frame.Run.Node) (before : World) (budget : Nat)
    (ops : SpineAll (fun n => localStorageOp n.start.getOp = true) F)
    (finished : F.exit = .ok (.finished data s))
    (edges : ∀ n ∈ Frame.Run.spine F.run, ∀ nx, n.parentNext = some nx →
      observe n.start.state.world.state - observe nx.start.state.world.state ≤ (charge n).getD 0)
    (enough : observe before.state - observe F.start.state.world.state +
      ((Frame.Run.spine F.run).filterMap charge).sum ≤ budget) :
    ∃ left last, within holder token (fun u => observe u.state) budget before (did F.run) =
      some (left, last) ∧ observe last.state = observe s.world.state := by
  generalize lengthEq : (Frame.Run.spine F.run).length = len
  induction len using Nat.strong_induction_on generalizing F before budget with
  | ind len ih =>
    let gap := observe before.state - observe F.start.state.world.state
    have pay : gap ≤ budget := Nat.le_trans (Nat.le_add_right _ _) enough
    have enter : fallTo (fun u => observe u.state) budget before F.start.state.world =
        some (budget - gap) := by
      exact ite_eq_left pay
    rcases F with ⟨r, out, t⟩
    cases t with
    | halt step =>
      have permitted := ops _ (spine_self_mem _)
      have noDelete : r.getOp ≠ some (.halt .selfdestruct) := by
        intro destroyed
        change localStorageOp r.getOp = true at permitted
        rw [destroyed] at permitted
        cases permitted
      change out = .ok (.finished data s) at finished
      subst out
      refine ⟨budget - gap, r.state.world, ?_,
        congrArg observe (finished_step_state noDelete step).1.symm⟩
      rw [did, within, enter]
      change within holder token _ _ _ [] = _
      rw [within]
    | @next r pc st out step tail =>
      let n : Frame.Run.Node := ⟨r, out, .next step tail⟩
      let nx : Frame.Run.Node := ⟨_, out, tail⟩
      have next : n.parentNext = some nx := rfl
      have spine := spine_of_parentNext_some next
      have subset : ∀ a ∈ Frame.Run.spine nx.run, a ∈ Frame.Run.spine n.run :=
        fun a ha => spine.symm ▸ List.mem_cons_of_mem n ha
      have cost := edges n (spine_self_mem n) nx next
      have sum : ((Frame.Run.spine n.run).filterMap charge).sum =
          (charge n).getD 0 + ((Frame.Run.spine nx.run).filterMap charge).sum := by
        rw [spine, List.filterMap_cons]
        cases charge n <;> simp only [Option.getD, List.sum_cons, Nat.zero_add]
      have bound : gap + ((Frame.Run.spine n.run).filterMap charge).sum ≤ budget := enough
      rw [sum] at bound
      have tailBound : observe r.state.world.state - observe nx.start.state.world.state +
          ((Frame.Run.spine nx.run).filterMap charge).sum ≤ budget - gap := by
        change observe r.state.world.state - observe nx.start.state.world.state ≤ _ at cost
        omega
      have shorter : (Frame.Run.spine nx.run).length < len := by
        rw [← lengthEq]
        change (Frame.Run.spine nx.run).length < (Frame.Run.spine n.run).length
        rw [spine, List.length_cons]
        exact Nat.lt_succ_self _
      obtain ⟨left, last, walked, endpoint⟩ :=
        ih _ shorter nx r.state.world (budget - gap)
        (fun a ha => ops a (subset a ha)) finished
        (fun a ha b h => edges a (subset a ha) b h) tailBound rfl
      refine ⟨left, last, ?_, endpoint⟩
      rw [did, within, enter]
      exact walked
    | callDone step | callRan step | callDoneEnd step | callRanEnd step =>
      obtain ⟨m, opcode, _⟩ := spawn_opcode step
      have impossible := ops _ (spine_self_mem _)
      change localStorageOp r.getOp = true at impossible
      rw [opcode] at impossible
      cases impossible

/-- A local frame stays within the sum of its spine allowances when each edge's fall
fits its own allowance. The finishing halt preserves the persistent-state observation. -/
theorem within_of_local_spine {holder token : Address} {observe : State → Nat}
    {F : Frame.Run.Node} {data : Bytes} {s : Frame.State} {budget : Nat}
    (ops : SpineAll (fun n => localStorageOp n.start.getOp = true) F)
    (finished : F.exit = .ok (.finished data s))
    (charge : Frame.Run.Node → Option Nat)
    (edges : ∀ n ∈ Frame.Run.spine F.run, ∀ nx, n.parentNext = some nx →
      observe n.start.state.world.state - observe nx.start.state.world.state ≤ (charge n).getD 0)
    (enough : ((Frame.Run.spine F.run).filterMap charge).sum ≤ budget) :
    ∃ left last, within holder token (fun u => observe u.state) budget F.start.state.world (did F.run) =
      some (left, last) ∧ observe last.state = observe s.world.state :=
  within_local_from F F.start.state.world budget ops finished edges
    (by rw [Nat.sub_self, Nat.zero_add]; exact enough)

end Blanc.V4.Headline
