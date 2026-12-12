import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallSubscribed
import AxiomAudit

/-! # Exact axiom checks of the withdrawal made by a call, with or without a subscriber -/

#expect_axioms Blanc.Chain.ReachedOutside.trans [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.RulesOver.append_step [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.outsideCall_noRequest_inCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawnIn_call_subscribed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_withdraws_in_call [propext, Classical.choice, Quot.sound]
