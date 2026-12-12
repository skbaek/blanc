import Blanc.Composition.Uniswap.V4.Proof.RulesAtRoot
import AxiomAudit

/-! # Axiom audit for the token rules over a call and a recorded root -/

#expect_axioms Blanc.V4.Headline.RulesOver.of_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.RulesOver.of_executionDid [propext, Classical.choice, Quot.sound]
