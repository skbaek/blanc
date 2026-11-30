import Blanc.Lift.StepFacts

/-! # Inputs of successful word operations -/

namespace Blanc.Lift

open Jaune

/-- A successful binary word operation has both of its input words. -/
theorem step_binary_inputs {ctx : CallContext} {s s' : Frame.State} {op : PlainOp}
    {f : U256 → U256 → U256} {cost : Nat}
    (family : PlainOp.family op = .word (.binary f cost))
    (step : NextOp.Run ctx s (.plain op) s') :
    ∃ x y rest, s.stack = x :: y :: rest := by
  obtain ⟨_, args, rest, stack, _, _, _⟩ := step_word_ok family step
  rcases args with ⟨x, y⟩
  exact ⟨x, y, rest, by simpa only [WordRow.binary, Words.toList, List.cons_append, List.nil_append] using stack⟩

end Blanc.Lift
