import Blanc.Composition.Uniswap.V4.Proof.ConductGivesKeptInside
import AxiomAudit

/-! # Exact axiom checks of the conduct connector inside a withdrawal call -/

#expect_axioms Blanc.V4.Proof.attempt_outside_iff [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptAsReadInside_of_conduct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_conduct_gives_kept_inside_proved [propext, Classical.choice, Quot.sound]
