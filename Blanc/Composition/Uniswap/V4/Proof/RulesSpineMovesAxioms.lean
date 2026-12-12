import Blanc.Composition.Uniswap.V4.Proof.RulesSpineMoves
import AxiomAudit

/-! # Axiom audit for lifting token rules from stores to committed frame moves -/

#expect_axioms Blanc.V4.Headline.MoveOK.of_words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.SpineMoveRules.movesFrom [propext, Classical.choice, Quot.sound]
