import Blanc.Composition.Uniswap.V4.Proof.IntegrityApprovalEntries
import AxiomAudit

/-! # Exact axiom audit for the three approval-entry frame rules -/

#expect_axioms Blanc.V4.Proof.approval_entries_frame_rules [propext, Classical.choice, Quot.sound]
