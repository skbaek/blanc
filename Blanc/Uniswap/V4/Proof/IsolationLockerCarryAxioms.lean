import Blanc.Uniswap.V4.Proof.IsolationLockerCarry
import AxiomAudit

/-! # Exact axiom audit for WP5 part (b): the quiet rows and the locker carry -/

#expect_axioms Blanc.V4.Proof.approval_entries_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.permit_entries_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.transfer_entries_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.subscribe_entries_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.multicall_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.view_entries_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.external_views_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.fallback_entries_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.permit2_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.initializePool_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.other_entry_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posm_quiet_off_requests [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posm_noTStore_of_not_shell [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.locker_held_of_scope [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.locker_entered [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.not_shell [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.HeldFrm.locker_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.heldCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.request_lockHeld [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.held_below [propext, Classical.choice, Quot.sound]
