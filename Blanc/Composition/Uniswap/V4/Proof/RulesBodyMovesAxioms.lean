import Blanc.Composition.Uniswap.V4.Proof.RulesBodyMoves
import AxiomAudit

/-! # Axiom audit for composing root rules over recorded block operations -/

#expect_axioms Blanc.V4.Headline.rulesOver_body [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.rulesInBlock_of_roots [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.rulesOver_didSoFar [propext, Classical.choice, Quot.sound]
