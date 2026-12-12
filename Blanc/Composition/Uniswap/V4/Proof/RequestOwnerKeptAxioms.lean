import Blanc.Composition.Uniswap.V4.Proof.RequestOwnerKept
import AxiomAudit

/-! # Exact axiom checks of the owner-word carry's pieces -/

#expect_axioms Blanc.V4.Proof.transfer_noSStore_of_unlocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.approval_entries_sparesOwner [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.permit_entries_sparesOwner [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.subscribe_entries_sparesOwner [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.multicall_sparesOwner [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.residual_entry_noSStore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.external_view_noSStore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.other_entry_noSStore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.other_entry_sparesOwner [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.transferEntry_of_rowB2c [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posm_sparesOwner_of_unlocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.manager_not_precompile [propext]
