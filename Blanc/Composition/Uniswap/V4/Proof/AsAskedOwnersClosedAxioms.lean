import Blanc.Composition.Uniswap.V4.Proof.AsAskedOwnersClosed
import AxiomAudit

/-! # Exact axiom checks of the closed owner facts and headlines -/

#expect_axioms Blanc.V4.Proof.mintOwnerBefore_of_rounds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintKeepsOwnerAfter_of_rounds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.removalRequestIsolated_of_rounds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintRequestIsolated_of_rounds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.v4_removes_as_asked_closed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.v4_adds_as_asked_owners_closed [propext, Classical.choice, Quot.sound]
