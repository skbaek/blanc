import Blanc.CL.TickMathWord

/-!
# `TickMath` with its reverts, on the integer specification

`getSqrtPriceAtTick` and `getTickAtSqrtPrice` as the rest of the `Blanc.CL` specification calls
them: the integer functions of `Blanc.CL.TickMath` on the contract's domain and `none` (revert)
outside it. Each is proved equal to the spike's word-level transcription on every value of the
argument's Solidity type (`int24`, `uint160`), so callers inherit the contract's behaviour
without unfolding words.
-/

namespace Blanc.CL.TickMath

/-- `TickMath.getSqrtPriceAtTick`: reverts unless `|tick| ≤ MAX_TICK`. -/
def getSqrtPriceAtTick (t : Int) : Option Nat :=
  if -887272 ≤ t ∧ t ≤ 887272 then some (sqrtPriceAtTick t) else none

/-- `TickMath.getTickAtSqrtPrice`: reverts unless `MIN_SQRT_PRICE ≤ p < MAX_SQRT_PRICE`. -/
def getTickAtSqrtPrice (p : Nat) : Option Int :=
  if minSqrtPrice ≤ p ∧ p < maxSqrtPrice then some (tickAtSqrtPrice p) else none

theorem getSqrtPriceAtTick_eq_word {t : Int} (h1 : -2 ^ 23 ≤ t) (h2 : t < 2 ^ 23) :
    (getSqrtPriceAtTickW t).map BitVec.toNat = getSqrtPriceAtTick t := by
  unfold getSqrtPriceAtTick
  by_cases hd : -887272 ≤ t ∧ t ≤ 887272
  · rw [ite_eq_left hd, getSqrtPriceAtTickW_eq hd.1 hd.2]
    have := sqrtPriceAtTick_lt_two_pow_160 hd.1 hd.2
    simp only [Option.map_some]
    rw [toNat_w_of_lt (by omega)]
  · rw [ite_eq_right hd, getSqrtPriceAtTickW_revert h1 h2 (by omega)]
    rfl

theorem getTickAtSqrtPrice_eq_word {p : Nat} (hp : p < 2 ^ 160) :
    getTickAtSqrtPriceW p = getTickAtSqrtPrice p := by
  unfold getTickAtSqrtPrice
  by_cases hd : minSqrtPrice ≤ p ∧ p < maxSqrtPrice
  · rw [ite_eq_left hd, getTickAtSqrtPriceW_eq hd.1 hd.2]
  · rw [ite_eq_right hd, getTickAtSqrtPriceW_revert hp (by omega)]

theorem getSqrtPriceAtTick_some {t : Int} (h1 : -887272 ≤ t) (h2 : t ≤ 887272) :
    getSqrtPriceAtTick t = some (sqrtPriceAtTick t) := by
  unfold getSqrtPriceAtTick; rw [ite_eq_left ⟨h1, h2⟩]

end Blanc.CL.TickMath
