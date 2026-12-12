import Blanc.Composition.Uniswap.V4.Proof.WithdrawalLiquidityKept
import AxiomAudit

/-! # Exact axiom audit for the liquidity-kept composition (T3) -/

#expect_axioms Blanc.V4.Headline.withdrawalEndpoints_of_kept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.hasSubscriber_of_flag
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.position_eq_of_recordKept
  [propext, Classical.choice, Quot.sound]
