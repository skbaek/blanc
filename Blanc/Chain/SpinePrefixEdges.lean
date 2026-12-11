import Blanc.Chain.SpineBridgeFacts
import Blanc.Lift.Store

/-!
# A world property along a stretch of a frame's spine

`spine_all_of_edges` (`SpineInvariant`) carries a property over a whole spine. Its prefix form,
`spine_prefix_of_edges`: from the frame's first node to a node `y` of its spine, if every node
strictly before `y` passes the property on to the next node, it holds at `y`. Contract-neutral.
-/

namespace Blanc.Chain

open Jaune Blanc.Lift

/-- **A world property carried along a stretch of a frame's spine**: from the frame's first node to
a node `y` of its spine, if every node before `y` passes the property on to the next. -/
theorem spine_prefix_of_edges {P : World → Prop} :
    ∀ (pre : List Frame.Run.Node) {G y : Frame.Run.Node},
      pre ++ Frame.Run.spine y.run = Frame.Run.spine G.run → P G.start.state.world →
      (∀ w ∈ pre, ∀ n, w.parentNext = some n → P w.start.state.world → P n.start.state.world) →
      P y.start.state.world
  | [], G, y, split, initial, _ => by
    have head : (Frame.Run.spine y.run)[0]? = (Frame.Run.spine G.run)[0]? := by rw [← split]; rfl
    rcases y with ⟨ry, oy, ty⟩
    rcases G with ⟨rG, oG, tG⟩
    rw [spine_zero, spine_zero, Option.some.injEq] at head
    cases head
    exact initial
  | w :: rest, G, y, split, initial, edge => by
    have headG : (Frame.Run.spine G.run)[0]? = some w := by rw [← split]; rfl
    have isG : w = G := by
      rcases G with ⟨rG, oG, tG⟩
      rw [spine_zero, Option.some.injEq] at headG
      exact headG.symm
    subst isG
    cases next : w.parentNext with
    | none =>
      exfalso
      rcases w with ⟨rw, ow, tw⟩
      cases tw <;> simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next <;>
        simp only [Frame.Run.spine, List.cons_append, List.cons.injEq, List.append_eq_nil_iff] at split <;>
        exact (List.ne_nil_of_mem (spine_self_mem y)) split.2.2
    | some n =>
      rw [spine_of_parentNext_some next, List.cons_append, List.cons.injEq] at split
      exact spine_prefix_of_edges rest split.2 (edge w List.mem_cons_self n next initial)
        fun x hx => edge x (List.mem_cons_of_mem _ hx)

end Blanc.Chain
