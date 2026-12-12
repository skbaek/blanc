import Blanc.Lift.MemFacts
import Jaune.MessageCall.StaticcallEffects

/-! # Memory bounds for writes and the STATICCALL output window -/

namespace Blanc.Lift

open Jaune

/-- A nonempty write covers its bytes. -/
theorem memory_size_write_ge (m : Memory) (index : Nat) {bs : Bytes} (h : bs ≠ []) :
    index + bs.length ≤ (m.write index bs).size := by
  cases bs with
  | nil => exact absurd rfl h
  | cons b bs =>
    simp only [Memory.write]
    split
    · split <;> assumption
    · simp only [ceil32]
      split <;> omega

/-- A static call changes memory bytes only within the requested output window. -/
theorem step_staticcall_memory {ctx : CallContext} {s s' : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hrun : NextOp.Run ctx s (.message .staticcall) s') :
    (∃ flag, s'.stack = flag :: rest) ∧
      s'.memory.AgreeOn 0 oi.toNat s.memory ∧
      (∀ j, oi.toNat + os.toNat ≤ j → s'.memory.byteAt j = s.memory.byteAt j) := by
  obtain ⟨hstack, bytes, hlen, hmem⟩ := NextOp.staticcall_run_effects hs hrun
  refine ⟨hstack, ?_, ?_⟩
  · intro j _ hj2
    rw [hmem, Memory.byteAt_write_of_lt hj2, Memory.byteAt_extends]
  · intro j hj
    rw [hmem, Memory.byteAt_write_of_ge (by omega), Memory.byteAt_extends]

end Blanc.Lift
