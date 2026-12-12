import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinTxParts
import AxiomAudit

/-! # Axiom audit for the transaction-level join's position and code premises -/

#expect_axioms Blanc.V4.Lp.positionParts_of_same [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.subscriberAt_of_same [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ticksLive_of_relOn [propext, Classical.choice, Quot.sound]
