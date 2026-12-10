import Blanc.Uniswap.V4.Proof.IntegrityPermitEntries
import AxiomAudit

/-! # Exact axiom audit for the permit-entry frame rules -/

#expect_axioms Blanc.V4.Proof.permit_frame_rules [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.permit_entries_frame_rules [propext, Classical.choice, Quot.sound]
