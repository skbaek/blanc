import Blanc.Composition.Uniswap.V4.Proof.IntegritySubscribe
import AxiomAudit

/-! # Exact axiom audit for the subscription-entry frame rules -/

#expect_axioms Blanc.V4.Proof.subscribe_entries_frame_rules [propext, Classical.choice, Quot.sound]
