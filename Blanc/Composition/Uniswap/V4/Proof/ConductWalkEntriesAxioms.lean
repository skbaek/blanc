import Blanc.Composition.Uniswap.V4.Proof.ConductWalkEntries
import AxiomAudit

/-! # Axiom audit for W1 (`PosmTokenEntriesName`) and the rows' naming lemmas -/

#expect_axioms Blanc.V4.Proof.posm_token_entries_name [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.approval_entries_name [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.transfer_entries_name [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.subscribe_entries_name [propext, Classical.choice, Quot.sound]
