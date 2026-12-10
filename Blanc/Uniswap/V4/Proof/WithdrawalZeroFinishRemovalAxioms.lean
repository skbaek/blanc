import Blanc.Uniswap.V4.Proof.WithdrawalZeroFinishRemoval
import AxiomAudit

/-! # Exact axiom audit for the fee-only ETH and token callback -/

#expect_axioms Blanc.V4.Lp.etherToken_finishZeroRemoval
  [propext, Classical.choice, Quot.sound]
