import Blanc.Lift.NextTrace

/-! # Straight-line prefixes of structured frame runs -/

namespace Blanc.Lift

open Jaune

/-- Expose the actual continuing steps before the structured continuation. -/
theorem SFunc.RunSpine.splitNexts {c : Cert} {ops : List NextOp} {nd : Frame.Run.Node}
    {tail : SFunc} {endN : Option Frame.Run.Node}
    (run : SFunc.RunSpine c nd (ops.foldr SFunc.next tail) endN) :
    ∃ mid, NextTrace ops nd mid ∧ SFunc.RunSpine c mid tail endN := by
  induction ops generalizing nd with
  | nil => exact ⟨nd, rfl, run⟩
  | cons op ops ih =>
    cases run with
    | next decoded step next _ body =>
      obtain ⟨mid, trace, continuation⟩ := ih body
      exact ⟨mid, ⟨_, next, decoded, step, trace⟩, continuation⟩

end Blanc.Lift
