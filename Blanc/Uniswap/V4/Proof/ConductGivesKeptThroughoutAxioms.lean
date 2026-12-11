import Blanc.Uniswap.V4.Proof.ConductGivesKeptThroughout
import AxiomAudit

/-! # Exact axiom checks of the conduct connector over the withdrawal's span -/

#expect_axioms Blanc.V4.Proof.keptBy_nil [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outsideCrossK [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptSpanBlocks [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptLanding [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptThroughout_of_conduct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_conduct_gives_kept_throughout_proved [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.keptAsReadThroughout_of_conduct [propext, Classical.choice, Quot.sound]
