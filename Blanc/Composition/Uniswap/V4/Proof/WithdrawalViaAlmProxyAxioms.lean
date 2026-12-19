import Blanc.Composition.Uniswap.V4.Proof.WithdrawalViaAlmProxy
import AxiomAudit

/-! # Exact axiom checks for a withdrawal through ALMProxy -/

#expect_axioms Blanc.V4.almProxy_bytes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.almProxy_not_precompile [propext]
#expect_axioms Blanc.V4.requestOf_length [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.requestOf_bounds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.supportedReply_of_request [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.callsTried_inside [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.TriedInNext.inside [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.tried_step_context [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.CallTried.withinAttempt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.siblingWithinAttempt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.tried_direct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.CallMade.kept_child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.almProxy_forward [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_withdraws_through_alm_proxy_proved [propext, Classical.choice, Quot.sound]
