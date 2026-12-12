import Blanc.Composition.Uniswap.V4.Proof.AddsAsAskedClosed
import AxiomAudit

#expect_axioms Blanc.V4.Proof.mintPostState [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.v4_adds_as_asked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.v4_removes_as_asked_of_owner [propext, Classical.choice, Quot.sound]
