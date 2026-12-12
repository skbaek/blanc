import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinHeadline
import AxiomAudit

/-! # Axiom audit for the withdrawal withdrawn from the headline's pieces -/

#expect_axioms Blanc.V4.Headline.v4_withdrawn_of_headline_parts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.removalPaymentSiteAt_of_execution [propext, Classical.choice, Quot.sound]
