import Blanc.CL.Model.ModifyWF

/-!
# The two controls

The laws depend on the contract's rounding direction at exactly two places, and each control
shows that the step the proof takes there fails when that rounding is turned around.

* **(i), removal rounded up.** Fact (i) for a removal (`own_principal_le`, through
  `modifyLiquidity_law`) uses that the principal credited, `principalDown`, is at most the exact
  principal removed. Rounded up instead, it is not: one unit of liquidity whose token-1 principal
  spans one unit of price is credited `⌈1/2^96⌉ = 1` while the exact principal removed is `1/2^96`
  (`control_removal_up`). The operation-level counter-instance (the same rounding in the model's
  `modifyLiquidity`, law slack `−0.004`) is the adversarial run's first control.
* **(ii), fee credit rounded up.** Fact (ii) (`claims_le_potential`, through `claim_le_value`)
  uses that the fees the contract computes, `feesOwed`, are at most the exact fees
  (`feesOwed_le_feesExact`). Rounded up instead, they are not: one unit of growth on one unit of
  liquidity owes `⌈1/2^128⌉ = 1` against an exact `1/2^128` (`control_fee_up`). The
  operation-level counter-instance (bridge slack `−2.000`) is the adversarial run's second.
-/

namespace Blanc.CL.Model

open SqrtPriceMath

/-- **Control (i).** The removal credit rounded up exceeds the exact principal removed. -/
theorem control_removal_up :
    ¬ ∀ L a b : Nat, (amount1Ceil L a b : ℚ) ≤ amount1Exact L a b := by
  intro h
  have h1 := h 1 0 1
  have e1 : amount1Ceil 1 0 1 = 1 := by decide
  have e2 : amount1Exact 1 0 1 = 1 / 2 ^ 96 := by
    unfold amount1Exact
    rw [show 1 * (max 0 1 - min 0 1) = 1 from rfl, Nat.cast_one]
  rw [e1, e2] at h1
  norm_num only at h1

/-- **Control (ii).** The fees owed rounded up exceed the exact fees. -/
theorem control_fee_up :
    ¬ ∀ inside last L : Nat,
      (Jaune.ceilDiv (subW inside last * L) (2 ^ 128) : ℚ) ≤ feesExact inside last L := by
  intro h
  have h1 := h 1 0 1
  have e1 : Jaune.ceilDiv (subW 1 0 * 1) (2 ^ 128) = 1 := by decide
  have e2 : feesExact ((1 : Nat) : Int) ((0 : Nat) : Int) 1 = 1 / 2 ^ 128 := by
    unfold feesExact
    norm_num only
  rw [e1, e2] at h1
  norm_num only at h1

end Blanc.CL.Model
