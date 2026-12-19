import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinExec
import AxiomAudit

/-! # Axiom audit for the withdrawal's transaction at the execution level -/

#expect_axioms Blanc.V4.Lp.authorizationList_of_feeMarket [propext, Classical.choice]
#expect_axioms Blanc.V4.Lp.transactionPrepare_ok [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.transactionPrepare_entry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.topPrepare_call_ok [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.resolveCodeDelegation_entry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.enterWith_run_of_value_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.isRunAs_of_sendsAs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.isRun_of_sends [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.entryStorage_of_prepares [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.samePosition_at_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.samePosition_at_call_of_integrity [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.currency1_token_of_headline [propext, Classical.choice, Quot.sound]
