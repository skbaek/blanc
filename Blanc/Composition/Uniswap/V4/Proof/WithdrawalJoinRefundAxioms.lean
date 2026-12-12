import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinRefund
import AxiomAudit

/-! # Axiom audit for the refund counter of a fee-market transaction's call -/

#expect_axioms Blanc.V4.Lp.transactionPrepare_refundFacts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.topLevelPrepare_noAuthorizations [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.refund_of_isRun [propext, Classical.choice, Quot.sound]
