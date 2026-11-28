import Blanc.CL.Model.ModifyWF

/-!
# The two lemma-level controls

The laws depend on the contract's rounding direction at several places, not two: fact (i) uses
that an addition charges the principal rounded up (`principalUp`, `own_principal_le`) and a
removal credits it rounded down; that a swap step's input is rounded up and its output down
(`computeSwapStep_laws_left`/`_right`), which rests on the next price's rounding
(`getNextSqrtPriceFromAmount0RoundingUp` up, `…Amount1RoundingDown` down, `NextPrice.lean`); and
that a step's or a donation's credit to the fee growth is floored (`growthCredit_mul_le`); fact
(ii) uses that the fees the contract computes are floored (`feesOwed_le_feesExact`) and the
principal it would credit is rounded down (`principalDown_le_exact`). The two controls below each
turn one of these around on a lemma instance and show that the step the proof takes there fails.
The operation-level control, a variant of the model's `modifyLiquidity` whose removal credits the
principal rounded up, refutes the law itself at a well-formed state: `control_modify_up`
(`ControlsOp.lean`).

* **(i), removal rounded up.** Fact (i) for a removal (`own_principal_le`, through
  `modifyLiquidity_law`) uses that the principal credited, `principalDown`, is at most the exact
  principal removed. Rounded up instead, it is not: one unit of liquidity whose token-1 principal
  spans one unit of price is credited `⌈1/2^96⌉ = 1` while the exact principal removed is `1/2^96`
  (`control_removal_up`). At operation level: `control_modify_up`. (The adversarial run's first
  control row, law slack `−0.004`, mutated the checker's charge, not the operation.)
* **(ii), fee credit rounded up.** Fact (ii) (`claims_le_potential`, through `claim_le_value`)
  uses that the fees the contract computes, `feesOwed`, are at most the exact fees
  (`feesOwed_le_feesExact`). Rounded up instead, they are not: one unit of growth on one unit of
  liquidity owes `⌈1/2^128⌉ = 1` against an exact `1/2^128` (`control_fee_up`). The
  adversarial run's second control row (bridge slack `−2.000`) mutated the checker's claim, not
  an operation of the model.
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
