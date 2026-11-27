import Blanc.CL.TickMathMono

/-!
# The inverse of the tick price: reduction to the bracket at the interval ends

`tickAtSqrtPrice` forms two candidates, `tickLow p` and `tickHigh p`, from the fixed-point
logarithm `log2Q64 p`, and picks one with a single forward evaluation. This module proves:

* the logarithm is nondecreasing in the price (`log2Q64_mono`), so both candidates are
  (`tickLow_mono`, `tickHigh_mono`). The register the loop squares can fall when an emitted bit
  rises, so the induction (`logBits_mono`) carries the emitted bits and the register together:
  a bit that rises outweighs everything the remaining steps can emit (`logBits_lt`);
* the candidates are never more than one apart (`tickLow_le_tickHigh`,
  `tickHigh_le_tickLow_add_one`): the two offsets sum to less than `2^128`;
* hence, for a tick `t` whose interval ends satisfy the **bracket**
  `tickLow (P (t + 1) - 1) ≤ t ≤ tickHigh (P t)`, every price `p` with `P t ≤ p < P (t + 1)`
  has `tickAtSqrtPrice p = t` (`tickAtSqrtPrice_eq_of_bracket`).

The bracket itself is a statement about the 1,774,544 ticks and is proved elsewhere.
-/

namespace Blanc.CL.TickMath

/-! ## The squaring loop -/

theorem logBits_succ (n r : Nat) :
    logBits (n + 1) r =
      r * r / 2 ^ 127 / 2 ^ 128 * 2 ^ (50 + n) +
        logBits n (r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128)) := rfl

/-- One squaring step from a register below `2^128` emits a bit (0 or 1) and leaves a register
below `2^128`. -/
theorem sq_step_bounds {r : Nat} (hr : r < 2 ^ 128) :
    r * r / 2 ^ 127 / 2 ^ 128 ≤ 1 ∧
      r * r / 2 ^ 127 / 2 ^ (r * r / 2 ^ 127 / 2 ^ 128) < 2 ^ 128 := by
  have hrr : r * r < 2 ^ 256 := by
    calc r * r < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul'' hr hr
      _ = 2 ^ 256 := by rw [← Nat.pow_add]
  have h2 : r * r / 2 ^ 127 < 2 ^ 129 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
    exact hrr
  have hf : r * r / 2 ^ 127 / 2 ^ 128 ≤ 1 := by
    have : r * r / 2 ^ 127 / 2 ^ 128 < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]
      calc r * r / 2 ^ 127 < 2 ^ 129 := h2
        _ = 2 * 2 ^ 128 := by rw [Nat.pow_succ, Nat.mul_comm]
    omega
  refine ⟨hf, ?_⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hf with h0 | h1
  · rw [h0, Nat.pow_zero, Nat.div_one]
    rw [Nat.div_eq_zero_iff_lt (by positivity)] at h0
    exact h0
  · rw [h1, Nat.pow_one, Nat.div_lt_iff_lt_mul (by decide)]
    calc r * r / 2 ^ 127 < 2 ^ 129 := h2
      _ = 2 ^ 128 * 2 := by rw [Nat.pow_succ]

/-- Everything `n` steps can emit is below the weight of the bit before them. -/
theorem logBits_lt : ∀ (n : Nat) {r : Nat}, r < 2 ^ 128 → logBits n r < 2 ^ (50 + n)
  | 0, _, _ => by
      show 0 < 2 ^ (50 + 0)
      positivity
  | n + 1, r, hr => by
      rw [logBits_succ]
      obtain ⟨hf, hr'⟩ := sq_step_bounds hr
      have ih := logBits_lt n hr'
      have hpow : (2 : Nat) ^ (50 + (n + 1)) = 2 * 2 ^ (50 + n) := by
        rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_comm]
      rw [hpow]
      have : r * r / 2 ^ 127 / 2 ^ 128 * 2 ^ (50 + n) ≤ 1 * 2 ^ (50 + n) :=
        Nat.mul_le_mul_right _ hf
      omega

/-- The emitted bits are monotone in the register (lexicographically: a rising bit outweighs
the register's fall). -/
theorem logBits_mono :
    ∀ (n : Nat) {r s : Nat}, r ≤ s → s < 2 ^ 128 → logBits n r ≤ logBits n s
  | 0, _, _, _, _ => Nat.le_refl _
  | n + 1, r, s, hrs, hs => by
      have hr : r < 2 ^ 128 := Nat.lt_of_le_of_lt hrs hs
      rw [logBits_succ, logBits_succ]
      obtain ⟨hfr, hr'⟩ := sq_step_bounds hr
      obtain ⟨hfs, hs'⟩ := sq_step_bounds hs
      have h2 : r * r / 2 ^ 127 ≤ s * s / 2 ^ 127 :=
        Nat.div_le_div_right (Nat.mul_le_mul hrs hrs)
      have hf : r * r / 2 ^ 127 / 2 ^ 128 ≤ s * s / 2 ^ 127 / 2 ^ 128 :=
        Nat.div_le_div_right h2
      rcases Nat.lt_or_eq_of_le hf with hlt | heq
      · -- the bit rises from 0 to 1
        have h0 : r * r / 2 ^ 127 / 2 ^ 128 = 0 := by omega
        have h1 : s * s / 2 ^ 127 / 2 ^ 128 = 1 := by omega
        have := logBits_lt n hr'
        rw [h0] at this
        rw [h0, h1]
        omega
      · -- the same bit: the registers stay ordered
        rw [heq]
        rw [heq] at hr'
        have := logBits_mono n (Nat.div_le_div_right (c := 2 ^ (s * s / 2 ^ 127 / 2 ^ 128)) h2) hs'
        omega

/-! ## Normalisation -/

theorem normReg_lt {x : Nat} (_hx : x ≠ 0) : normReg x (Nat.log2 x) < 2 ^ 128 := by
  have hlt : x < 2 ^ (Nat.log2 x + 1) := Nat.lt_log2_self
  unfold normReg
  split
  · rw [Nat.div_lt_iff_lt_mul (by positivity), ← Nat.pow_add]
    have : 128 + (Nat.log2 x - 127) = Nat.log2 x + 1 := by omega
    rw [this]
    exact hlt
  · have : 2 ^ 128 = 2 ^ (Nat.log2 x + 1) * 2 ^ (127 - Nat.log2 x) := by
      rw [← Nat.pow_add]
      congr 1
      omega
    rw [this]
    exact Nat.mul_lt_mul_of_pos_right hlt (by positivity)

theorem normReg_mono {x y m : Nat} (h : x ≤ y) : normReg x m ≤ normReg y m := by
  unfold normReg
  split
  · exact Nat.div_le_div_right h
  · exact Nat.mul_le_mul_right _ h

theorem logBits_normReg_lt {x : Nat} (hx : x ≠ 0) :
    logBits 14 (normReg x (Nat.log2 x)) < 2 ^ 64 :=
  logBits_lt 14 (normReg_lt hx)

/-! ## The logarithm and the candidates are monotone -/

theorem log2_mono {x y : Nat} (hx : x ≠ 0) (h : x ≤ y) : Nat.log2 x ≤ Nat.log2 y := by
  have hy : y ≠ 0 := by omega
  rw [Nat.le_log2 hy]
  exact Nat.le_trans (Nat.log2_self_le hx) h

/-- **The fixed-point logarithm is nondecreasing in the price.** -/
theorem log2Q64_mono {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) : log2Q64 p ≤ log2Q64 q := by
  have hx : p * 2 ^ 32 ≠ 0 := by positivity
  have hy : q * 2 ^ 32 ≠ 0 := by
    have : 0 < q := by omega
    positivity
  have hxy : p * 2 ^ 32 ≤ q * 2 ^ 32 := Nat.mul_le_mul_right _ hpq
  have hm := log2_mono hx hxy
  unfold log2Q64
  have bx := logBits_normReg_lt hx
  have bq := logBits_normReg_lt hy
  rcases Nat.lt_or_eq_of_le hm with hlt | heq
  · have hlt' : ((Nat.log2 (p * 2 ^ 32) : Int) - 128) + 1 ≤ (Nat.log2 (q * 2 ^ 32) : Int) - 128 := by
      omega
    have : (((Nat.log2 (p * 2 ^ 32) : Int) - 128) + 1) * 2 ^ 64 ≤
        ((Nat.log2 (q * 2 ^ 32) : Int) - 128) * 2 ^ 64 :=
      Int.mul_le_mul_of_nonneg_right hlt' (by positivity)
    have e : (((Nat.log2 (p * 2 ^ 32) : Int) - 128) + 1) * 2 ^ 64 =
        ((Nat.log2 (p * 2 ^ 32) : Int) - 128) * 2 ^ 64 + 2 ^ 64 := by ring
    have bx' : ((logBits 14 (normReg (p * 2 ^ 32) (Nat.log2 (p * 2 ^ 32))) : Nat) : Int) < 2 ^ 64 := by
      exact_mod_cast bx
    have bq' : (0 : Int) ≤ ((logBits 14 (normReg (q * 2 ^ 32) (Nat.log2 (q * 2 ^ 32))) : Nat) : Int) :=
      Int.natCast_nonneg _
    linarith
  · rw [← heq]
    have := logBits_mono 14 (normReg_mono (m := Nat.log2 (p * 2 ^ 32)) hxy)
      (by rw [heq]; exact normReg_lt hy)
    have : ((logBits 14 (normReg (p * 2 ^ 32) (Nat.log2 (p * 2 ^ 32))) : Nat) : Int) ≤
        ((logBits 14 (normReg (q * 2 ^ 32) (Nat.log2 (p * 2 ^ 32))) : Nat) : Int) := by
      exact_mod_cast this
    linarith

theorem shiftRight128_eq (x : Int) : x >>> 128 = x / 2 ^ 128 := Int.shiftRight_eq_div_pow x 128

theorem tickLow_mono {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) : tickLow p ≤ tickLow q := by
  unfold tickLow
  rw [shiftRight128_eq, shiftRight128_eq]
  apply Int.ediv_le_ediv (by positivity)
  have := Int.mul_le_mul_of_nonneg_right (log2Q64_mono hp hpq) (c := logScale) (by decide)
  omega

theorem tickHigh_mono {p q : Nat} (hp : 0 < p) (hpq : p ≤ q) : tickHigh p ≤ tickHigh q := by
  unfold tickHigh
  rw [shiftRight128_eq, shiftRight128_eq]
  apply Int.ediv_le_ediv (by positivity)
  have := Int.mul_le_mul_of_nonneg_right (log2Q64_mono hp hpq) (c := logScale) (by decide)
  omega

/-! ## The candidates are at most one apart -/

theorem tickLow_le_tickHigh (p : Nat) : tickLow p ≤ tickHigh p := by
  unfold tickLow tickHigh
  rw [shiftRight128_eq, shiftRight128_eq]
  apply Int.ediv_le_ediv (by positivity)
  have : (0 : Int) ≤ lowOffset + highOffset := by decide
  omega

theorem tickHigh_le_tickLow_add_one (p : Nat) : tickHigh p ≤ tickLow p + 1 := by
  unfold tickLow tickHigh
  rw [shiftRight128_eq, shiftRight128_eq]
  have hs : lowOffset + highOffset < 2 ^ 128 := by decide
  generalize log2Q64 p * logScale = x
  unfold lowOffset highOffset at hs ⊢
  omega

/-! ## The selection -/

theorem sqrtPriceAtTick_pos (t : Int) : 0 < sqrtPriceAtTick t := by
  unfold sqrtPriceAtTick
  have h1 := one_le_ratioAtAbs t.natAbs
  have h2 := ratioAtAbs_le t.natAbs
  split
  · have : 1 ≤ u256Max / ratioAtAbs t.natAbs := by
      rw [Nat.le_div_iff_mul_le (by omega), Nat.one_mul]
      exact Nat.le_trans h2 (by decide)
    omega
  · omega

/-- **The inverse returns the tick whose interval holds the price**, for every tick whose two
interval ends satisfy the bracket. -/
theorem tickAtSqrtPrice_eq_of_bracket {t : Int}
    (hlo : tickLow (sqrtPriceAtTick (t + 1) - 1) ≤ t) (hhi : t ≤ tickHigh (sqrtPriceAtTick t))
    {p : Nat} (hp1 : sqrtPriceAtTick t ≤ p) (hp2 : p < sqrtPriceAtTick (t + 1)) :
    tickAtSqrtPrice p = t := by
  have hP := sqrtPriceAtTick_pos t
  have hl : tickLow p ≤ t :=
    Nat.lt_of_lt_of_le hP hp1 |> fun h => (tickLow_mono h (by omega)).trans hlo
  have hh : t ≤ tickHigh p := hhi.trans (tickHigh_mono hP hp1)
  have g1 := tickLow_le_tickHigh p
  have g2 := tickHigh_le_tickLow_add_one p
  unfold tickAtSqrtPrice
  split
  · omega
  · split
    · rename_i hne hle
      by_contra hne'
      have e : tickHigh p = t + 1 := by omega
      rw [e] at hle
      omega
    · rename_i hne hle
      by_contra hne'
      have e : tickHigh p = t := by omega
      rw [e] at hle
      omega

end Blanc.CL.TickMath
