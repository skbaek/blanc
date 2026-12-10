import Blanc.Chain.SpineBridgeFacts

/-! # Transporting world predicates along a frame's own continuation steps -/

namespace Blanc.Chain

open Jaune

/-- An entry-world property preserved by every continuation holds everywhere on the spine. -/
theorem spine_all_of_edges {P : World → Prop} {F : Frame.Run.Node}
    (initial : P F.start.state.world)
    (edge : ∀ w ∈ Frame.Run.spine F.run, ∀ n, w.parentNext = some n →
      P (w.start.state.world) → P (n.start.state.world)) :
    ∀ n ∈ Frame.Run.spine F.run, P (n.start.state.world) := by
  intro n mem
  obtain ⟨i, atIndex⟩ := List.mem_iff_getElem?.mp mem
  clear mem
  induction i generalizing n with
  | zero =>
    rcases F with ⟨r, out, run⟩
    rw [spine_zero run, Option.some.injEq] at atIndex
    exact atIndex ▸ initial
  | succ i ih =>
    have before : i < (Frame.Run.spine F.run).length :=
      Nat.lt_of_succ_lt (List.getElem?_eq_some_iff.mp atIndex).1
    let w := (Frame.Run.spine F.run)[i]
    have atPrior : (Frame.Run.spine F.run)[i]? = some w := List.getElem?_eq_getElem before
    exact edge w (List.mem_of_getElem? atPrior) n (spine_next F.run i w n atPrior atIndex) (ih w atPrior)

end Blanc.Chain
