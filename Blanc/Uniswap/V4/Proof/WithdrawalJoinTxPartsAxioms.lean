import Blanc.Uniswap.V4.Proof.WithdrawalJoinTxParts
import AxiomAudit

/-! # Axiom audit for the transaction-level join's position and code premises -/

#expect_axioms Blanc.V4.Lp.managerInPlace_of_landing [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.positionParts_of_same [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.wordsApart_of_landing [propext, Classical.choice, Quot.sound]
