import Blanc.Composition.Uniswap.V4.Proof.RulesPrefixMoves
import AxiomAudit

/-! # Axiom audit for token rules up to a node in a frame in progress -/

#expect_axioms Blanc.V4.Headline.PrefixMoveRules.withItems [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.PrefixMoveRules.rulesOver [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.RulesOver.append_site [propext, Classical.choice, Quot.sound]
