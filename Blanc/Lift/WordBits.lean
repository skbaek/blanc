import Jaune.WordBits
import Jaune.WordFacts
import Jaune.WordRepresentation

/-!
# What Jaune's word facts leave out: the `BitVec` reading of bit operations, and word laws

Jaune states the numeric reading of word `|||`, `&&&`, `^^^`, `~~~`, `>>>` and `<<<`
(`Jaune.WordBits`: `U256.toNat_or`, ..., `U256.toNat_shiftRight`) and of the signed operations
(`Jaune.SignedWord`). This module keeps only what Jaune does not state: the `BitVec 256` forms of
`OR`, `AND`, `XOR` and `SHR` through `WordRepresentation.encode` (`encode_or`, `encode_and`,
`encode_xor`, `encode_shiftRight`), and basic `U256` word facts (`U256.add_assoc`,
`U256.and_comm`, `U256.eq_of_encode`, `U256.xor_xor_cancel`, `U256.sub_eq_zero_iff'`,
`toNat_add_lt`, `ltCheck_eq`, `U256.add_toU256_zero`), which Jaune does not state.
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

open WordRepresentation in
theorem U256.eq_of_encode {x y : U256} (h : encode x = encode y) : x = y := by
  rw [← decode_encode x, h, decode_encode]

open WordRepresentation in
theorem U256.xor_xor_cancel (a b : U256) : (a.xor b).xor b = a :=
  U256.eq_of_encode (by rw [encode_xor, encode_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])

open WordRepresentation in
theorem U256.sub_eq_zero_iff' {x y : U256} : x - y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : encode x - encode y = 0 := by rw [← encode_sub, h]; rfl
    have h2 : encode x = encode y := by
      have := congrArg (· + encode y) h1
      rw [BitVec.sub_add_cancel] at this
      rw [this]; exact BitVec.zero_add _
    apply U256.toNat_inj
    rw [← encode_toNat, h2, encode_toNat]
  · rintro rfl
    apply U256.toNat_inj
    rw [← encode_toNat, encode_sub, BitVec.sub_self]
    rfl

theorem toNat_add_lt (x y : U256) : (x + y).toNat = (x.toNat + y.toNat) % 2 ^ 256 := by
  rw [U256.toNat_add, Nat.lowBits_eq]

theorem ltCheck_eq (a b : U256) : a.ltCheck b = if a.toNat < b.toNat then Bytes.toU256 [1] else Bytes.toU256 [] := by
  by_cases h : a.toNat < b.toNat
  · rw [if_pos h]
    unfold U256.ltCheck
    rw [if_pos (U256.lt_iff_toNat_lt_toNat.mpr h)]
    rfl
  · rw [if_neg h]
    exact U256.ltCheck_eq_zero_iff.mpr (fun h' => h (U256.lt_iff_toNat_lt_toNat.mp h'))

theorem U256.add_toU256_zero (x : U256) : x + Nat.toU256 0 = x := by
  apply U256.toNat_inj
  rw [U256.toNat_add_toU256_of_lt (by have := U256.toNat_lt x; omega), Nat.add_zero]

end Blanc.Lift.WordBits
