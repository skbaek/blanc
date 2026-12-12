import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPayoutPositionKept
import AxiomAudit

/-! # Axiom audit for T3 part 3 (the payout keeps the position) -/

#expect_axioms Blanc.V4.Headline.withdrawal_payout_positionKept_any [propext, Classical.choice, Quot.sound]
