import Blanc.Chain.AddrWords

/-! # Unshifted hash slots and address mapping preimages -/

namespace Blanc.Chain

open Jaune

theorem hashSlot_zero (x : Bytes) : hashSlot x 0 = keccakN x := by
  unfold hashSlot keccakN
  rw [Nat.add_zero, Nat.mod_eq_of_lt (U256.toNat_lt _)]

theorem mapPre_length (a : Address) (b : Nat) : (mapPre (addrWord a) b).length = 64 := by
  rw [mapPre, List.length_append, addrWord_length, wordOf, U256.length_toBytes]

end Blanc.Chain
