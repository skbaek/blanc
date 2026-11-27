import Blanc.CL.SwapFuel

/-!
# The tick of a price, as a bracket

Every price in `[MIN_SQRT_PRICE, MAX_SQRT_PRICE)` lies in exactly one tick interval
`[P(t), P(t + 1))` (`exists_tick_bracket`), so what `getTickAtSqrtPrice` returns is that tick
(`getTickAtSqrtPrice_spec`). With `sqrtPriceAtTick_le` (monotonicity, non-strict). Hoist
candidates for `Blanc/CL/TickMathBracket.lean`.
-/

namespace Blanc.CL.TickMath

theorem sqrtPriceAtTick_le {a b : Int} (ha : -887272 ≤ a) (hab : a ≤ b) (hb : b ≤ 887272) :
    sqrtPriceAtTick a ≤ sqrtPriceAtTick b := by
  rcases Int.lt_or_eq_of_le hab with h | h
  · exact le_of_lt (sqrtPriceAtTick_lt ha h hb)
  · rw [h]

/-- Below a tick price, the tick is below. -/
theorem lt_of_sqrtPriceAtTick_lt {a b : Int} (ha : a ≤ 887272) (hb : -887272 ≤ b)
    (h : sqrtPriceAtTick a < sqrtPriceAtTick b) : a < b := by
  by_contra hc
  have := sqrtPriceAtTick_le hb (show b ≤ a by omega) ha
  omega

private theorem bracket_aux {p : Nat} (h1 : minSqrtPrice ≤ p) : ∀ k : Nat, k ≤ 1774544 →
    p < sqrtPriceAtTick (-887272 + k) →
    ∃ t, -887272 ≤ t ∧ t < 887272 ∧ sqrtPriceAtTick t ≤ p ∧ p < sqrtPriceAtTick (t + 1)
  | 0, _, h => by
    rw [Nat.cast_zero, add_zero, sqrtPriceAtTick_minTick] at h; omega
  | k + 1, hk, h => by
    by_cases hc : sqrtPriceAtTick (-887272 + k) ≤ p
    · refine ⟨-887272 + k, by omega, by omega, hc, ?_⟩
      have e : -887272 + (k : Int) + 1 = -887272 + ((k + 1 : Nat) : Int) := by push_cast; ring
      rw [e]; exact h
    · exact bracket_aux h1 k (by omega) (by omega)

/-- **Every valid price lies in a tick interval.** -/
theorem exists_tick_bracket {p : Nat} (h1 : minSqrtPrice ≤ p) (h2 : p < maxSqrtPrice) :
    ∃ t, -887272 ≤ t ∧ t < 887272 ∧ sqrtPriceAtTick t ≤ p ∧ p < sqrtPriceAtTick (t + 1) :=
  bracket_aux h1 1774544 (le_refl _) (by
    have e : (-887272 : Int) + ((1774544 : Nat) : Int) = 887272 := by norm_num only
    rw [e, sqrtPriceAtTick_maxTick]; exact h2)

/-- **What `getTickAtSqrtPrice` returns brackets the price.** -/
theorem getTickAtSqrtPrice_spec {p : Nat} {t : Int} (h : getTickAtSqrtPrice p = some t) :
    -887272 ≤ t ∧ t < 887272 ∧ sqrtPriceAtTick t ≤ p ∧ p < sqrtPriceAtTick (t + 1) := by
  unfold getTickAtSqrtPrice at h
  by_cases hp : minSqrtPrice ≤ p ∧ p < maxSqrtPrice
  · rw [if_pos hp, Option.some.injEq] at h
    obtain ⟨t0, a, b, c, d⟩ := exists_tick_bracket hp.1 hp.2
    rw [tickAtSqrtPrice_eq a b c d] at h
    subst h
    exact ⟨a, b, c, d⟩
  · rw [if_neg hp] at h; cases h

end Blanc.CL.TickMath
