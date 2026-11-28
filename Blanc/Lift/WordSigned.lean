import Blanc.Lift.WordBits
import Jaune.SignedWord
import Mathlib.Data.Nat.Bitwise

/-!
# What Jaune's signed-word facts leave out

`Jaune.SignedWord` reads a word as the integer `U256.toInt` and states `SDIV`, `SMOD`, `SAR`,
`SIGNEXTEND`, `SLT` and `SGT` through it. This module keeps only what Jaune does not state, each
item for the reason given:

* `toInt_eq_encode`, `U256.toInt_inj`, `encode_eq_zero`, `encode_div`, `encode_sar`: the bridge to
  `BitVec 256` (`WordRepresentation.encode`), which `Jaune.SignedWord` does not draw;
* `U256.toInt_add`, `U256.toInt_sub`, `U256.toInt_mul`: wrap-around `+`, `-`, `*` on the signed
  reading (Jaune states them on `toNat` only);
* `toNat_emod_eq_toInt_emod`: a word's number and its signed reading agree modulo `2 ^ k`;
* `U256.toInt_eq_zero_iff`, `sltCheck_eq`, `sgtCheck_eq`: zero and `0`/`1` `SLT`/`SGT` forms;
* `toNat_eq_toInt_of_nonneg`, `toNat_ge_of_toInt_neg`, `toNat_lt_of_toInt_nonneg`,
  `toInt_toNat_of_nonneg`, `bmod128_bounds`, `bmod256_add`: signed/unsigned range bridges and
  wrapped signed bounds;
* `toNat_and_zero_sub`, `toNat_and_lowMask`: the lowest set bit `x & (0 - x)` and the mask of the
  low `k` bits.
-/

namespace Blanc.Lift.WordBits

open Jaune Jaune.WordRepresentation

theorem encode_eq_zero {x : U256} : encode x = 0 ↔ x = 0 :=
  ⟨fun h => equivalence.injective (h.trans encode_zero.symm), fun h => h ▸ encode_zero⟩

theorem getLsbD_encode (x : U256) (i : Nat) :
    (encode x).getLsbD i = (decide (i < 256) && x.toNat.testBit i) := by
  unfold encode
  rw [BitVec.getLsbD_ofNat]

theorem encode_div (x y : U256) : encode (x / y) = encode x / encode y := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_udiv, encode_toNat, encode_toNat]
  by_cases hy : y = 0
  · subst hy
    change (U256.divMod x 0).1.toNat = _
    unfold U256.divMod
    rw [if_pos rfl, show (0 : U256).toNat = 0 from rfl, Nat.div_zero]
  · change (U256.divMod x y).1.toNat = _
    unfold U256.divMod
    rw [if_neg hy, U256.toNat_toU256_of_lt
      (lt_of_le_of_lt (Nat.div_le_self _ _) (U256.toNat_lt x))]

/-- Jaune's signed reading of a word is the `BitVec` one of its encoding. -/
theorem toInt_eq_encode (x : U256) : x.toInt = (encode x).toInt := by
  rw [BitVec.toInt_eq_toNat_cond, encode_toNat, U256.toInt]
  by_cases h : x.toNat < 2 ^ 255
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
    norm_num only

theorem U256.toInt_inj {x y : U256} (h : x.toInt = y.toInt) : x = y := by
  have : encode x = encode y := BitVec.eq_of_toInt_eq (by rw [← toInt_eq_encode, ← toInt_eq_encode, h])
  exact equivalence.injective this

theorem encode_sar (x : U256) (n : Nat) :
    encode (U256.arithmeticShiftRight x n) = (encode x).sshiftRight n := by
  apply BitVec.eq_of_toInt_eq
  rw [← toInt_eq_encode, U256.toInt_arithmeticShiftRight, BitVec.toInt_sshiftRight,
    ← toInt_eq_encode]

theorem U256.toInt_add (x y : U256) : (x + y).toInt = (x.toInt + y.toInt).bmod (2 ^ 256) := by
  rw [toInt_eq_encode, encode_add, BitVec.toInt_add, toInt_eq_encode, toInt_eq_encode]

theorem U256.toInt_sub (x y : U256) : (x - y).toInt = (x.toInt - y.toInt).bmod (2 ^ 256) := by
  rw [toInt_eq_encode, encode_sub, BitVec.toInt_sub, toInt_eq_encode, toInt_eq_encode]

theorem U256.toInt_mul (x y : U256) : (x * y).toInt = (x.toInt * y.toInt).bmod (2 ^ 256) := by
  rw [toInt_eq_encode, encode_mul, BitVec.toInt_mul, toInt_eq_encode, toInt_eq_encode]

/-- A word's number and its signed reading agree modulo any `2 ^ k`, `k ≤ 256`. -/
theorem toNat_emod_eq_toInt_emod (x : U256) {k : Nat} (hk : k ≤ 256) :
    (x.toNat : Int) % 2 ^ k = x.toInt % 2 ^ k := by
  unfold U256.toInt
  split
  · rfl
  · have hd : (2 : Int) ^ k ∣ 2 ^ 256 := pow_dvd_pow 2 hk
    obtain ⟨q, hq⟩ := hd
    rw [hq, Int.sub_eq_add_neg, ← Int.mul_neg, Int.add_mul_emod_self_left]

/-- `SLT` as `1` or `0`: Jaune states it as `≠ 0` and `= 0` equivalences. -/
theorem sltCheck_eq (x y : U256) : U256.sltCheck x y = if x.toInt < y.toInt then 1 else 0 := by
  unfold U256.sltCheck
  by_cases h : x.toInt < y.toInt
  · rw [if_pos (U256.signedLt_iff_toInt_lt.mpr h), if_pos h]
  · rw [if_neg (fun h' => h (U256.signedLt_iff_toInt_lt.mp h')), if_neg h]

/-! ### The lowest set bit: `x & (0 - x)` -/

/-- **`and(x, sub(0, x))` isolates the lowest set bit of `x`.** -/
theorem toNat_and_zero_sub {x : U256} {k : Nat} (hk256 : k < 256) (hk : x.toNat.testBit k = true)
    (hlow : ∀ j < k, x.toNat.testBit j = false) : (x &&& (0 - x)).toNat = 2 ^ k := by
  have he : encode (x &&& (0 - x)) = BitVec.twoPow 256 k := by
    rw [show x &&& (0 - x) = U256.and x (0 - x) from rfl, encode_and, encode_sub, encode_zero,
      show (0 : BitVec 256) - encode x = -encode x from BitVec.zero_sub _]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_neg, BitVec.getLsbD_twoPow, getLsbD_encode]
    simp only [hi, decide_true, Bool.true_and, hk256]
    by_cases hik : i = k
    · subst hik
      rw [hk]
      have : ¬ ∃ j < i, (encode x).getLsbD j = true := by
        rintro ⟨j, hj, hj'⟩
        rw [getLsbD_encode, hlow j hj, Bool.and_false] at hj'
        exact Bool.false_ne_true hj'
      simp only [this, decide_false, decide_true, Bool.true_xor, Bool.not_false, Bool.and_self]
    · rw [decide_eq_false (Ne.symm hik)]
      by_cases hik' : i < k
      · rw [hlow i hik', Bool.false_and]
      · have : ∃ j < i, (encode x).getLsbD j = true :=
          ⟨k, by omega, by rw [getLsbD_encode, hk, decide_eq_true hk256, Bool.true_and]⟩
        simp only [this, decide_true, Bool.xor_true, Bool.and_not_self]
  rw [← encode_toNat, he, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk256)]

/-- `AND` with the mask of the low `k` bits is the remainder modulo `2 ^ k`. -/
theorem toNat_and_lowMask (x : U256) {k : Nat} (hk : k ≤ 256) :
    (x &&& Nat.toU256 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [show x &&& Nat.toU256 (2 ^ k - 1) = U256.and x (Nat.toU256 (2 ^ k - 1)) from rfl,
    U256.toNat_and, U256.toNat_toU256_of_lt (by
    have : 2 ^ k ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) hk
    omega), Nat.and_two_pow_sub_one_eq_mod]

theorem U256.toInt_eq_zero_iff {x : U256} : x.toInt = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply U256.toInt_inj
    rw [h]; rfl
  · rintro rfl; rfl

/-- `SGT` as `1` or `0`: Jaune states it as `= 0` equivalence and strict order. -/
theorem sgtCheck_eq (x y : U256) : U256.sgtCheck x y = if y.toInt < x.toInt then 1 else 0 := by
  by_cases h : y.toInt < x.toInt
  · rw [if_pos h]
    unfold U256.sgtCheck
    rw [if_pos (U256.signedGt_iff_toInt_lt.mpr h)]
  · rw [if_neg h]
    exact U256.sgtCheck_eq_zero_iff.mpr h

theorem toNat_eq_toInt_of_nonneg {v : U256} (h : 0 ≤ v.toInt) : (v.toNat : Int) = v.toInt := by
  unfold U256.toInt at h ⊢
  have := U256.toNat_lt v
  split at h
  · rw [if_pos ‹_›]
  · omega

theorem toNat_ge_of_toInt_neg {v : U256} (h : v.toInt < 0) : 2 ^ 255 ≤ v.toNat := by
  unfold U256.toInt at h
  split at h <;> omega

theorem toNat_lt_of_toInt_nonneg {x : U256} (h : 0 ≤ x.toInt) : x.toNat < 2 ^ 255 := by
  unfold U256.toInt at h
  have := U256.toNat_lt x
  split at h <;> omega

theorem toInt_toNat_of_nonneg {s0 : U256} (h : ¬ s0.toInt < 0) : s0.toInt.toNat = s0.toNat := by
  unfold U256.toInt at h ⊢
  have := U256.toNat_lt s0
  split at h <;> omega

theorem bmod128_bounds (x : Int) : -2 ^ 127 ≤ x.bmod (2 ^ 128) ∧ x.bmod (2 ^ 128) < 2 ^ 127 := by
  have h1 := Int.le_bmod (x := x) (m := 2 ^ 128) (by decide)
  have h2 := Int.bmod_lt (x := x) (m := 2 ^ 128) (by decide)
  norm_num only at h1 h2 ⊢
  omega

/-- `bmod 2^256` of a sum of two `int256` values, by the side it wraps. -/
theorem bmod256_add {X Y : Int} (hx1 : -2 ^ 255 ≤ X) (hx2 : X < 2 ^ 255) (hy1 : -2 ^ 255 ≤ Y)
    (hy2 : Y < 2 ^ 255) :
    (X + Y).bmod (2 ^ 256) =
      if 2 ^ 255 ≤ X + Y then X + Y - 2 ^ 256 else if X + Y < -2 ^ 255 then X + Y + 2 ^ 256 else X + Y := by
  rw [Int.bmod_def]
  norm_num only at hx1 hx2 hy1 hy2 ⊢
  split_ifs <;> omega

end Blanc.Lift.WordBits
