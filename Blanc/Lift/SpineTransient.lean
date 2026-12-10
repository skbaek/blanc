import Blanc.Chain.MessageTransient
import Blanc.Lift.SpinePrefix
import Blanc.Lift.StoreKeys

/-! # Transient storage between consecutive nodes without a spawned call -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A non-call continuation preserves all transient storage if it does not execute TSTORE.
This includes message instructions that return before entering a child frame. -/
theorem quiet_parentNext_transient {n m : Frame.Run.Node}
    (quiet : IsCallNode n = false) (next : n.parentNext = some m)
    (noStore : n.start.context.code.getOp n.start.pc ≠ some (.next (.plain .tstore))) :
    m.start.state.world.transientStorage = n.start.state.world.transientStorage := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd => cases next
  | callDone | callRan => cases quiet
  | next hs rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst m
    rcases step_next_pc hs with ⟨op, hop, _⟩ | ⟨j, hj, _⟩
    · by_cases msg : ∃ x, op = .message x
      · obtain ⟨x, rfl⟩ := msg
        exact step_message_next_transient hop hs
      · exact Keys.NextOp.Run.transient_eq (fun x eq => msg ⟨x, eq⟩)
          (fun eq => noStore (eq ▸ hop)) ⟨_, _, Or.inl (Except.ok.inj ((step_of_next hop).symm.trans hs))⟩
    · have keep := JumpOp.runCore_wk (R := fun _ τ => τ = r.state.world.transientStorage)
        r.pc r.context rfl j
      rw [step_of_jumpOp hj] at hs
      unfold JumpOp.step at hs
      split at hs
      · cases hs
      · rename_i pc state he
        rw [he] at keep
        cases hs
        exact keep

end Blanc.Lift
