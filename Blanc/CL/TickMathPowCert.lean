import Blanc.CL.TickMathInverse
import Jaune.MulDiv
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.GCongr

/-!
# Interval certificates for powers of `1.0001`, by repeated squaring (no logarithm)

The bracket of `getTickAtSqrtPrice` compares powers of `c = 1.0001` with powers of two. Every
such power here is `c^(2^n)`, bounded by repeated squaring in floating form: a pair `(m, k)`
stands for `m · 2^k` (`k : ℤ`), and one squaring step keeps a 256-bit mantissa, rounding down
for a lower bound (`lowChain`) and up for an upper bound (`upChain`). The soundness lemmas
(`lowChain_spec`, `upChain_spec`) are proved once, symbolically; only the mantissas, which stay
below `2^257`, are ever computed. No `Real.log`, and no number of more than a few hundred bits is
evaluated.

Also Bernoulli's inequality in the two forms the bracket uses.
-/

namespace Blanc.CL.TickMath

open Jaune

/-- `c = 1.0001`, the tick base. -/
def cQ : ℚ := 10001 / 10000

theorem cQ_pos : (0 : ℚ) < cQ := by unfold cQ; norm_num only
theorem one_le_cQ : (1 : ℚ) ≤ cQ := by unfold cQ; norm_num only

theorem two_zpow_pos (k : ℤ) : (0 : ℚ) < 2 ^ k := zpow_pos (by norm_num only) k

/-- The normalising shift of a squared mantissa, keeping it in `[2^255, 2^257)`. -/
def shiftOf (n : Nat) : Nat := if 2 ^ 511 ≤ n then 256 else 255

/-- One squaring, rounding the mantissa down. -/
def lowStep (p : Nat × Int) : Nat × Int :=
  (p.1 * p.1 / 2 ^ shiftOf (p.1 * p.1), 2 * p.2 + shiftOf (p.1 * p.1))

/-- One squaring, rounding the mantissa up. -/
def upStep (p : Nat × Int) : Nat × Int :=
  (ceilDiv (p.1 * p.1) (2 ^ shiftOf (p.1 * p.1)), 2 * p.2 + shiftOf (p.1 * p.1))

/-- A lower bound `m · 2^k ≤ c^(2^n)`. -/
def lowChain : Nat → Nat × Int
  | 0 => (10001 * 2 ^ 255 / 10000, -255)
  | n + 1 => lowStep (lowChain n)

/-- An upper bound `c^(2^n) ≤ M · 2^k`. -/
def upChain : Nat → Nat × Int
  | 0 => (ceilDiv (10001 * 2 ^ 255) 10000, -255)
  | n + 1 => upStep (upChain n)

private theorem zpow_two_mul_add (k : ℤ) (j : Nat) :
    (2 : ℚ) ^ (2 * k + (j : ℤ)) = 2 ^ j * (2 ^ k) ^ 2 := by
  rw [zpow_add₀ (by norm_num only), zpow_natCast, mul_comm (2 : ℤ) k, zpow_mul, zpow_two, pow_two,
    mul_comm]

theorem lowStep_spec {v : ℚ} {p : Nat × Int} (hv : (p.1 : ℚ) * 2 ^ p.2 ≤ v) :
    ((lowStep p).1 : ℚ) * 2 ^ (lowStep p).2 ≤ v ^ 2 := by
  obtain ⟨m, k⟩ := p
  simp only [lowStep] at hv ⊢
  have h1 : ((m * m / 2 ^ shiftOf (m * m) : Nat) : ℚ) * 2 ^ shiftOf (m * m) ≤ (m : ℚ) * m := by
    have := Nat.div_mul_le_self (m * m) (2 ^ shiftOf (m * m)); exact_mod_cast this
  have h0 : (0 : ℚ) ≤ (m : ℚ) * 2 ^ k := mul_nonneg (Nat.cast_nonneg _) (two_zpow_pos k).le
  have hk : (0 : ℚ) ≤ (2 ^ k) ^ 2 := sq_nonneg _
  rw [zpow_two_mul_add]
  calc ((m * m / 2 ^ shiftOf (m * m) : Nat) : ℚ) * (2 ^ shiftOf (m * m) * (2 ^ k) ^ 2)
      = (((m * m / 2 ^ shiftOf (m * m) : Nat) : ℚ) * 2 ^ shiftOf (m * m)) * (2 ^ k) ^ 2 := by ring
    _ ≤ ((m : ℚ) * m) * (2 ^ k) ^ 2 := mul_le_mul_of_nonneg_right h1 hk
    _ = ((m : ℚ) * 2 ^ k) ^ 2 := by ring
    _ ≤ v ^ 2 := pow_le_pow_left₀ h0 hv 2

theorem upStep_spec {v : ℚ} {p : Nat × Int} (hv0 : 0 ≤ v) (hv : v ≤ (p.1 : ℚ) * 2 ^ p.2) :
    v ^ 2 ≤ ((upStep p).1 : ℚ) * 2 ^ (upStep p).2 := by
  obtain ⟨m, k⟩ := p
  simp only [upStep] at hv ⊢
  have h1 : (m : ℚ) * m ≤ (ceilDiv (m * m) (2 ^ shiftOf (m * m)) : Nat) * 2 ^ shiftOf (m * m) := by
    have := le_ceilDiv_mul (Nat.two_pow_pos (shiftOf (m * m))).ne' (m * m); exact_mod_cast this
  have hk : (0 : ℚ) ≤ (2 ^ k) ^ 2 := sq_nonneg _
  rw [zpow_two_mul_add]
  calc v ^ 2 ≤ ((m : ℚ) * 2 ^ k) ^ 2 := pow_le_pow_left₀ hv0 hv 2
    _ = ((m : ℚ) * m) * (2 ^ k) ^ 2 := by ring
    _ ≤ ((ceilDiv (m * m) (2 ^ shiftOf (m * m)) : Nat) * 2 ^ shiftOf (m * m)) * (2 ^ k) ^ 2 :=
        mul_le_mul_of_nonneg_right h1 hk
    _ = _ := by ring

/-- **The lower chain is sound**: `m · 2^k ≤ c^(2^n)`. -/
theorem lowChain_spec : ∀ n : Nat, ((lowChain n).1 : ℚ) * 2 ^ (lowChain n).2 ≤ cQ ^ (2 ^ n)
  | 0 => by
    simp only [lowChain, pow_zero, pow_one]
    have h : ((10001 * 2 ^ 255 / 10000 : Nat) : ℚ) * 10000 ≤ 10001 * 2 ^ 255 := by
      have := Nat.div_mul_le_self (10001 * 2 ^ 255) 10000; exact_mod_cast this
    unfold cQ
    rw [show ((-255 : Int)) = -((255 : Nat) : Int) by rfl, zpow_neg, zpow_natCast]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num only) (by norm_num only)]
    linarith
  | n + 1 => by
    rw [lowChain, pow_succ, pow_mul]
    exact lowStep_spec (lowChain_spec n)

/-- **The upper chain is sound**: `c^(2^n) ≤ M · 2^k`. -/
theorem upChain_spec : ∀ n : Nat, cQ ^ (2 ^ n) ≤ ((upChain n).1 : ℚ) * 2 ^ (upChain n).2
  | 0 => by
    simp only [upChain, pow_zero, pow_one]
    have h := le_ceilDiv_mul (by norm_num only : (10000 : Nat) ≠ 0) (10001 * 2 ^ 255)
    unfold cQ
    rw [show ((-255 : Int)) = -((255 : Nat) : Int) by rfl, zpow_neg, zpow_natCast]
    rw [← div_eq_mul_inv, div_le_div_iff₀ (by norm_num only) (by norm_num only)]
    exact_mod_cast h
  | n + 1 => by
    rw [upChain, pow_succ, pow_mul]
    exact upStep_spec (pow_nonneg cQ_pos.le _) (upChain_spec n)

/-! ### Bernoulli -/

/-- `(1 − x)^n ≥ 1 − n·x` for `0 ≤ x ≤ 1`. -/
theorem one_sub_pow_ge {x : ℚ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∀ n : Nat, 1 - n * x ≤ (1 - x) ^ n
  | 0 => by simp only [Nat.cast_zero, zero_mul, sub_zero, pow_zero, Std.le_refl]
  | n + 1 => by
    have ih := one_sub_pow_ge h0 h1 n
    have hx : 0 ≤ 1 - x := by linarith
    rw [pow_succ]
    have : (1 - n * x) * (1 - x) ≤ (1 - x) ^ n * (1 - x) := mul_le_mul_of_nonneg_right ih hx
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℚ) ≤ n) (mul_nonneg h0 h0)]

/-- `(1 + x)^n ≤ 1 / (1 − n·x)` for `0 ≤ x`, `n·x < 1`. -/
theorem one_add_pow_le {x : ℚ} (h0 : 0 ≤ x) (n : Nat) (hn : n * x < 1) :
    (1 + x) ^ n * (1 - n * x) ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hpos'
  · simp only [pow_zero, Nat.cast_zero, zero_mul, sub_zero, mul_one, Std.le_refl]
  have hx1 : x ≤ 1 := by
    have : (1 : ℚ) ≤ n := by exact_mod_cast hpos'
    nlinarith
  have hb := one_sub_pow_ge h0 hx1 n
  have hprod : (1 + x) ^ n * (1 - x) ^ n ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ (by nlinarith) (by nlinarith)
  have hpos : (0 : ℚ) ≤ (1 + x) ^ n := pow_nonneg (by linarith) n
  calc (1 + x) ^ n * (1 - n * x) ≤ (1 + x) ^ n * (1 - x) ^ n := mul_le_mul_of_nonneg_left hb hpos
    _ ≤ 1 := hprod

end Blanc.CL.TickMath
