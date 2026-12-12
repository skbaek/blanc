import Blanc.Composition.Uniswap.V4.Proof.IntegrityHeadline
import AxiomAudit

/-! # Axiom audit for the integrity headline and its companion -/

#expect_axioms Blanc.V4.Proof.v4_position_kept_of_pieces [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_position_kept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.spanCodeFacts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.closedAndSame_of_pieces [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_position_kept_throughout_proved [propext, Classical.choice, Quot.sound]
