import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscribedBooks
import AxiomAudit

/-! # Axiom audit for the books where a subscribed withdrawal's removal starts -/

#expect_axioms Blanc.V4.code_tried_calls [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.callsAmong_ownCalls_keeping_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ownCalls_did_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.firstLeg_rulesOver_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.firstLeg_rulesOver_of_behaves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.firstLeg_rulesOver [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.joinBooks_at_notified [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.joinBooks_at_notified_ether [propext, Classical.choice, Quot.sound]
