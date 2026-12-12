import Blanc.Chain.NestedCallRecord
import AxiomAudit

/-! Exact dependencies for the Chain/NestedCallRecord proofs. -/

#expect_axioms Blanc.Chain.CallView.visit_call_record [propext, Classical.choice, Quot.sound]
