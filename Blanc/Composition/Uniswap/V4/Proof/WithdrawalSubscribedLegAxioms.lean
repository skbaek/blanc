import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscribedLeg
import AxiomAudit

/-! # Axiom audit for the subscribed bundle's removal leg inside the transaction's call -/

#expect_axioms Blanc.V4.Headline.Lp.leg_ownCalls_sub_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.leg_ownCalls_sub [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.leg_everywhere_sub_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.leg_everywhere_sub [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.hashedBy_sub [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.FirstPaysOut.of_sub [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.MinimaMet.of_sub [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.BelowLimit.of_sub [propext, Classical.choice, Quot.sound]
