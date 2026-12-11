import Blanc.Chain.Slots

/-! Slot arithmetic for multiword Solidity mapping entries. -/

namespace Blanc.Chain

open Jaune

/-- Keep the preimage abstract when passing from a computed base to a field offset. -/
theorem hashSlot_add (pre : Bytes) (j : Nat) : (hashSlot pre 0 + j) % 2 ^ 256 = hashSlot pre j := by
  unfold hashSlot
  rw [Nat.add_zero, Nat.mod_add_mod]

end Blanc.Chain
