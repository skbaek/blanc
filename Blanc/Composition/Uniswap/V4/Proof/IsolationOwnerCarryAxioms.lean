import Blanc.Composition.Uniswap.V4.Proof.IsolationOwnerCarry
import AxiomAudit

/-! # Exact axiom checks of the owner word's carry -/

#expect_axioms Blanc.V4.Proof.recordCarryOn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.OwnerFrm.toRec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.OwnerFrm.descend [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.OwnerFrm.sparesOwner [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ownerCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.owner_of_recordKeptIn [propext, Classical.choice, Quot.sound]
