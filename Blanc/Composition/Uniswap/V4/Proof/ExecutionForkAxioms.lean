import Blanc.Composition.Uniswap.V4.Proof.ExecutionFork
import AxiomAudit

/-! # Exact axiom checks for fork provenance at V4 execution roots -/

#expect_axioms Blanc.V4.Proof.recordedRoot_managerFork [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.landingRoot_managerFork [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.triedNextRoot_managerFork [propext, Classical.choice, Quot.sound]
