import Blanc.Composition.Uniswap.V4.Proof.IntegrityTransfers
import AxiomAudit

/-! # Exact axiom audit for the three transfer-entry frame rules (row B2c) -/

#expect_axioms Blanc.V4.Proof.transfer_entries_frame_rules [propext, Classical.choice, Quot.sound]
