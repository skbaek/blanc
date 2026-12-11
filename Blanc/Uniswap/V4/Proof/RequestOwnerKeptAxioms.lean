import Blanc.Uniswap.V4.Proof.RequestOwnerKept
import AxiomAudit

/-! # Exact axiom checks of the owner-word carry's pieces -/

#expect_axioms Blanc.V4.Proof.transfer_noSStore_of_unlocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.approval_entries_sparesOwner [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.permit_entries_sparesOwner [propext, Classical.choice, Quot.sound]
