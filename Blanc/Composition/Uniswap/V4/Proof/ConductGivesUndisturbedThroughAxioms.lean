import Blanc.Composition.Uniswap.V4.Proof.ConductGivesUndisturbedThrough
import AxiomAudit

/-! # Exact axiom checks of the conduct connector over the moments through the withdrawal -/

#expect_axioms Blanc.V4.Proof.undisturbed_append_left [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.undisturbed_append [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.conduct_gives_undisturbed_through [propext, Classical.choice, Quot.sound]
