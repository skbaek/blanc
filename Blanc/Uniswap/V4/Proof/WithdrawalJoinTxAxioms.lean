import Blanc.Uniswap.V4.Proof.WithdrawalJoinTx
import AxiomAudit

/-! # Axiom audit for the withdrawal join for the transaction -/

#expect_axioms Blanc.V4.Headline.Posm.code_size_ne []
#expect_axioms Blanc.V4.Headline.Lp.topPrepare_call_self [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.transactionPrepare_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.prepare_frame_of_carries [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.entered_of_prepares [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.entryWorld_of_prepares [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.ran_of_isRun [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawnIn_executionDid [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.returnsTo_of_execution [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_join_of_execution [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.returnsBack_of_execution [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_join_of_execution_books [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawn_of_carries [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_withdrawn_of_sends [propext, Classical.choice, Quot.sound]
