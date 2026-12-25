import Jaune.Machine
import Jaune.MulDiv

/-!
# What `CLZ` computes

Jaune evaluates `U256.leadingZeros` limb by limb. These facts read it on the word's value.

* `U256.leadingZeros_zero`: it is `256` at zero, and `U256.leadingZeros_eq`: at any other word it
  is `255 - Nat.log2 x.toNat`.
* `U256.testBit_leadingZeros` and `U256.testBit_eq_false_of_leadingZeros`: bit
  `255 - leadingZeros x` is the highest set bit; `U256.leadingZeros_bounds` says the same as an
  interval.
* `U256.leadingZeros_of_eq_two_pow`: at `2 ^ k` it is `255 - k`.
* `U256.toNat_toU256_leadingZeros`: the word `CLZ` pushes has this value.

They mention only Jaune's own functions, so Jaune is where they belong in the end.
-/

namespace Jaune

open Jaune

/-- A nonzero high part decides the logarithm of a joined number. -/
private theorem log2_join {a r k : Nat} (ha : a ≠ 0) (hr : r < 2 ^ k) :
    Nat.log2 (a * 2 ^ k + r) = Nat.log2 a + k := by
  have hk : 0 < 2 ^ k := Nat.two_pow_pos k
  have hne : a * 2 ^ k + r ≠ 0 := by
    have := Nat.mul_pos (Nat.pos_of_ne_zero ha) hk
    omega
  obtain ⟨lo, hi⟩ := (Nat.log2_eq_iff ha).mp rfl
  refine (Nat.log2_eq_iff hne).mpr ⟨?_, ?_⟩
  · rw [Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ lo) (Nat.le_add_right _ _)
  · rw [Nat.add_right_comm, Nat.pow_add]
    have := Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt hi)
    rw [Nat.succ_mul] at this
    omega

private theorem log2_limb_lt (x : UInt64) : Nat.log2 x.toNat < 64 := by
  by_cases h : x.toNat = 0
  · rw [h]
    decide
  · exact (Nat.log2_lt h).mpr (UInt64.toNat_lt x)

private theorem toNat_of_limbs (a b c d : UInt64) :
    U256.toNat ((a, b), (c, d)) =
      a.toNat * 2 ^ 192 + b.toNat * 2 ^ 128 + c.toNat * 2 ^ 64 + d.toNat := by
  have hb := UInt64.toNat_lt b
  have hc := UInt64.toNat_lt c
  have hd := UInt64.toNat_lt d
  change (((a.toNat <<< 64) ||| b.toNat) <<< 128) ||| ((c.toNat <<< 64) ||| d.toNat) = _
  rw [← Nat.shiftLeft_add_eq_or_of_lt hb, ← Nat.shiftLeft_add_eq_or_of_lt hd,
    ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]
  omega

private theorem limb_ne_zero {x : UInt64} (h : x ≠ 0) : x.toNat ≠ 0 :=
  fun hx => h (UInt64.toNat_inj.mp hx)

/-- The zero word has all `256` bits leading. -/
theorem U256.leadingZeros_zero : U256.leadingZeros 0 = 256 := by
  decide

/-- **At a nonzero word, `CLZ` is `255` less the position of the highest set bit.** -/
theorem U256.leadingZeros_eq {x : U256} (h : x ≠ 0) :
    U256.leadingZeros x = 255 - Nat.log2 x.toNat := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  have hb := UInt64.toNat_lt b
  have hc := UInt64.toNat_lt c
  have hd := UInt64.toNat_lt d
  have la := log2_limb_lt a
  have lb := log2_limb_lt b
  have lc := log2_limb_lt c
  have ld := log2_limb_lt d
  rw [toNat_of_limbs]
  unfold U256.leadingZeros UInt64.leadingZeros
  dsimp only
  by_cases ha0 : a = 0
  · by_cases hb0 : b = 0
    · by_cases hc0 : c = 0
      · have hd0 : d ≠ 0 := by
          rintro rfl
          subst ha0 hb0 hc0
          exact h rfl
        subst ha0 hb0 hc0
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, hd0, UInt64.toNat_zero, Nat.zero_mul,
          Nat.zero_add]
        omega
      · subst ha0 hb0
        simp only [ne_eq, not_true_eq_false, ↓reduceIte, hc0, not_false_eq_true,
          UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add]
        rw [log2_join (limb_ne_zero hc0) hd]
        omega
    · subst ha0
      simp only [ne_eq, not_true_eq_false, ↓reduceIte, hb0, not_false_eq_true,
        UInt64.toNat_zero, Nat.zero_mul, Nat.zero_add]
      rw [Nat.add_assoc, log2_join (limb_ne_zero hb0) (by omega)]
      omega
  · simp only [ne_eq, ↓reduceIte, ha0, not_false_eq_true]
    rw [Nat.add_assoc, Nat.add_assoc, log2_join (limb_ne_zero ha0) (by omega)]
    omega

private theorem log2_word_lt {x : U256} (h : x ≠ 0) : Nat.log2 x.toNat < 256 :=
  (Nat.log2_lt (U256.toNat_ne_zero h)).mpr (U256.toNat_lt x)

/-- A nonzero word has at most `255` leading zeros. -/
theorem U256.leadingZeros_lt {x : U256} (h : x ≠ 0) : U256.leadingZeros x < 256 := by
  rw [U256.leadingZeros_eq h]
  omega

/-- No word has more than `256` leading zeros. -/
theorem U256.leadingZeros_le (x : U256) : U256.leadingZeros x ≤ 256 := by
  by_cases h : x = 0
  · rw [h, U256.leadingZeros_zero]
  · exact Nat.le_of_lt (U256.leadingZeros_lt h)

/-- The word `CLZ` pushes has the count as its value. -/
theorem U256.toNat_toU256_leadingZeros (x : U256) :
    (U256.leadingZeros x).toU256.toNat = U256.leadingZeros x :=
  U256.toNat_toU256_of_lt (Nat.lt_of_le_of_lt (U256.leadingZeros_le x) (by decide))

/-- The highest set bit of a nonzero word, computed back from the count. -/
theorem U256.log2_eq_sub_leadingZeros {x : U256} (h : x ≠ 0) :
    Nat.log2 x.toNat = 255 - U256.leadingZeros x := by
  have := log2_word_lt h
  rw [U256.leadingZeros_eq h]
  omega

/-- A nonzero word lies between the power of two at `255 - leadingZeros x` and the next. -/
theorem U256.leadingZeros_bounds {x : U256} (h : x ≠ 0) :
    2 ^ (255 - U256.leadingZeros x) ≤ x.toNat ∧ x.toNat < 2 ^ (256 - U256.leadingZeros x) := by
  have bounds := (Nat.log2_eq_iff (U256.toNat_ne_zero h)).mp (U256.log2_eq_sub_leadingZeros h)
  have := U256.leadingZeros_lt h
  rwa [show 255 - U256.leadingZeros x + 1 = 256 - U256.leadingZeros x by omega] at bounds

/-- Bit `255 - leadingZeros x` of a nonzero word is set. -/
theorem U256.testBit_leadingZeros {x : U256} (h : x ≠ 0) :
    x.toNat.testBit (255 - U256.leadingZeros x) = true := by
  rw [← U256.log2_eq_sub_leadingZeros h]
  exact Nat.testBit_log2 (U256.toNat_ne_zero h)

/-- Every bit above `255 - leadingZeros x` is clear, for the zero word too. -/
theorem U256.testBit_eq_false_of_leadingZeros {x : U256} {i : Nat}
    (hi : 256 ≤ i + U256.leadingZeros x) : x.toNat.testBit i = false := by
  by_cases h : x = 0
  · rw [h, U256.toNat_zero, Nat.zero_testBit]
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.leadingZeros_bounds h).2
      (Nat.pow_le_pow_right (by decide) (by omega)))

/-- At a power of two, `CLZ` gives `255` less the exponent. -/
theorem U256.leadingZeros_of_eq_two_pow {x : U256} {k : Nat} (h : x.toNat = 2 ^ k) :
    U256.leadingZeros x = 255 - k := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [U256.toNat_zero] at h
    exact absurd h.symm (Nat.ne_of_gt (Nat.two_pow_pos k))
  rw [U256.leadingZeros_eq hx, h, Nat.log2_two_pow]

/-! ### Uses -/

/-- The exponent of a power of two is read off as `255 - CLZ`, on words. -/
example {x : U256} {k : Nat} (h : x.toNat = 2 ^ k) (hk : k < 256) :
    255 - (U256.leadingZeros x).toU256.toNat = k := by
  rw [U256.toNat_toU256_leadingZeros, U256.leadingZeros_of_eq_two_pow h]
  omega

/-- A word is a power of two exactly when it is the power at its highest set bit. -/
example {x : U256} (h : x ≠ 0) (bits : ∀ i, x.toNat.testBit i = true → i = 255 - U256.leadingZeros x) :
    x.toNat = 2 ^ (255 - U256.leadingZeros x) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_two_pow]
  by_cases hi : 255 - U256.leadingZeros x = i
  · rw [← hi, U256.testBit_leadingZeros h, decide_eq_true rfl]
  · rw [decide_eq_false hi]
    exact Bool.eq_false_iff.mpr fun set => hi (bits i set).symm

/-- Shifting a nonzero word right by the position of its highest set bit leaves one. -/
example {x : U256} (h : x ≠ 0) : x.toNat / 2 ^ (255 - U256.leadingZeros x) = 1 := by
  obtain ⟨lo, hi⟩ := U256.leadingZeros_bounds h
  have := U256.leadingZeros_lt h
  rw [show 256 - U256.leadingZeros x = 255 - U256.leadingZeros x + 1 by omega, Nat.pow_succ] at hi
  exact Nat.div_eq_of_lt_le (by omega) (by omega)

/-- The top half of a word is clear once it has `128` leading zeros. -/
example {x : U256} (h : 128 ≤ U256.leadingZeros x) : x.toNat.testBit 128 = false :=
  U256.testBit_eq_false_of_leadingZeros (by omega)

end Jaune
