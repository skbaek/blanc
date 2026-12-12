import Blanc.Lift.SpineStep

/-! # A context read on the execution spine -/

namespace Blanc.Lift

open Jaune

/-- A word instruction that depends only on the call context pushes the
selected field without changing memory or world. Specialize the opcode
and the projection to use it with `cpsStep_contextWord`. -/
theorem step_contextRead {op : PlainOp} {cost : Nat} {word : CallContext → U256}
    (row : op.family = .word (.context cost fun v => word v.context))
    {cx : CallContext} {s s' : Frame.State} (run : NextOp.Run cx s (.plain op) s') :
    s'.stack = word cx :: s.stack ∧ s'.memory = s.memory ∧ s'.world = s.world := by
  obtain ⟨_, _, _, st, mem, world, out⟩ := step_word_ok row run
  exact ⟨by rw [st]; exact out, mem, world⟩

end Blanc.Lift
