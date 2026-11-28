import Jaune.WordBits
import Jaune.WordRepresentation

/-!
# What Jaune's word facts leave out: the `BitVec` reading of bit operations, and two laws

Jaune states the numeric reading of word `|||`, `&&&`, `^^^`, `~~~`, `>>>` and `<<<`
(`Jaune.WordBits`: `U256.toNat_or`, ..., `U256.toNat_shiftRight`) and of the signed operations
(`Jaune.SignedWord`). This module keeps only what Jaune does not state: the `BitVec 256` forms of
`OR`, `AND`, `XOR` and `SHR` through `WordRepresentation.encode` (`encode_or`, `encode_and`,
`encode_xor`, `encode_shiftRight`), so that a bytecode computation reads as a `BitVec`
transcription, and `U256.add_assoc` and `U256.and_comm`, which Jaune does not state.
-/

namespace Blanc.Lift.WordBits

open Jaune

/-- Addition of words is associative (Jaune states commutativity only). -/
theorem U256.add_assoc (x y z : U256) : x + y + z = x + (y + z) := by
  apply U256.toNat_inj
  rw [U256.toNat_add, U256.toNat_add, U256.toNat_add, U256.toNat_add]
  simp only [Nat.lowBits]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- `AND` of words is commutative. -/
theorem U256.and_comm (x y : U256) : x &&& y = y &&& x := by
  rcases x with ⟨⟨a3, a2⟩, ⟨a1, a0⟩⟩
  rcases y with ⟨⟨b3, b2⟩, ⟨b1, b0⟩⟩
  change (⟨⟨a3 &&& b3, a2 &&& b2⟩, ⟨a1 &&& b1, a0 &&& b0⟩⟩ : U256) =
    ⟨⟨b3 &&& a3, b2 &&& a2⟩, ⟨b1 &&& a1, b0 &&& a0⟩⟩
  rw [UInt64.and_comm a3, UInt64.and_comm a2, UInt64.and_comm a1, UInt64.and_comm a0]

open WordRepresentation in
theorem encode_or (x y : U256) : encode (U256.or x y) = encode x ||| encode y := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_or, encode_toNat, encode_toNat]
  exact U256.toNat_or x y

open WordRepresentation in
theorem encode_and (x y : U256) : encode (U256.and x y) = encode x &&& encode y := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_and, encode_toNat, encode_toNat]
  exact U256.toNat_and x y

open WordRepresentation in
theorem encode_xor (x y : U256) : encode (U256.xor x y) = encode x ^^^ encode y := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_xor, encode_toNat, encode_toNat]
  exact U256.toNat_xor x y

open WordRepresentation in
theorem encode_shiftRight (x z : U256) : encode (x >>> z.toNat) = encode x >>> (encode z).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_ushiftRight, encode_toNat, encode_toNat, U256.toNat_shiftRight]

end Blanc.Lift.WordBits
