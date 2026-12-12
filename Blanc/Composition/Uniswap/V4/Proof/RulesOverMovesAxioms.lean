import Blanc.Composition.Uniswap.V4.Proof.RulesOverMoves
import AxiomAudit

/-! # Axiom audit for the token's rules along a stretch the two contracts' frames ran -/

#expect_axioms Blanc.V4.Headline.movesOK_did [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.callRules_of_ownCalls [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.RulesOver.of_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.callsAmong_ownCalls_keeping_ours [propext, Classical.choice, Quot.sound]
