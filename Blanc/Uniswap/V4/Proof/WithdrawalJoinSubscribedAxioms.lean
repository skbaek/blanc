import Blanc.Uniswap.V4.Proof.WithdrawalJoinSubscribed
import AxiomAudit

/-! # Axiom audit for a subscribed position's withdrawal -/

#expect_axioms Blanc.V4.Headline.withdrawal_run_of_frame_books_any [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.call_tried_of_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.removalCallWith_eq_withdrawalWith [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.legEndpoints_of_samePosition [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.leg_withdrawn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.unsubscribeFacts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.tried_eq_of_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.running_eta [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_withdrawn_subscribed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_withdrawn_of_headline_parts' [propext, Classical.choice, Quot.sound]
