import Blanc.Composition.Uniswap.V4.Proof.ConductGivesUndisturbedLanding
import AxiomAudit

/-! # Exact axiom checks of the conduct connector over the block in progress -/

#expect_axioms Blanc.V4.Proof.saltRootStep [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.saltLanding [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.not_liquidityCall_of_noSalt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.undisturbed_opsAmong_of_noSalt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.undisturbed_didSoFar [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.undisturbed_blocks_span [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.undisturbed_landing [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.undisturbed_through_landing [propext, Classical.choice, Quot.sound]
