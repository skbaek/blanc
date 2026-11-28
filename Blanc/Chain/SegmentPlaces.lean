import Blanc.Chain.SpineBridgeFacts

/-!
# A visit's point names the visit's frame (history part D7)

Goal `blanc-uniswap-line-v1`, unit hist-d7. Every visit of a history sits at the point
`eventPoint` makes of it, so the point's frame and path are the visit's context and path.
-/

namespace Blanc.Chain

open Jaune

private theorem visitsInRoots_history (hist : History) : VisitsInRoots hist.points := by
  unfold History.points
  rw [← List.singleton_append]
  refine vir_append (vir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl) ?_
  refine vir_flatMap _ _ fun x _ => ?_
  exact vir_append (vir_opsPoints _ _ _)
    (vir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl)

/-- **A visit's point lies in the visit's frame.** -/
theorem visit_frame (hist : History) (j : Nat) (pt : Point) (v : Frame.Run.Visit)
    (hj : hist.points[j]? = some pt) (hv : pt.visit = some v) :
    pt.frame = some v.node.start.context ∧ pt.path = some v.path ∧ pt.closes = false ∧
      pt.restored = false := by
  obtain ⟨-, -, -, -, -, -, -, -, o, rfl⟩ := visitsInRoots_history hist j pt v hj hv
  exact ⟨rfl, rfl, rfl, rfl⟩

end Blanc.Chain
