import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinSites
import AxiomAudit

/-! # Axiom audit for the withdrawal join with the per-site premises discharged -/

#expect_axioms Blanc.V4.Lp.OwnerFundedCallsKept.posm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.manager_withdrawal [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ownerRemoval_funded [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.negativeRemoval_fundedAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.RemovalPaymentSite.worst [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.wordsApart_of_books [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_negative_fundedExactOfBooks [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.flag_of_hasSubscriber [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_join_of_frame_books [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.lanesMeet_of_principal [propext, Classical.choice, Quot.sound]
