import Blanc.Composition.Uniswap.V4.Proof.ConductGivesUndisturbed
import AxiomAudit

/-! # Exact axiom checks of the conduct connector to the summed fee statement -/

#expect_axioms Blanc.V4.Proof.saltCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.saltRootRule [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.blockSaltCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.op_mem_opsIn_of_blockEndPlace_le [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_conduct_gives_undisturbed_proved [propext, Classical.choice, Quot.sound]
