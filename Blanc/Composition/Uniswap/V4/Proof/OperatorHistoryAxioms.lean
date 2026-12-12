import Blanc.Composition.Uniswap.V4.Proof.OperatorHistory
import AxiomAudit

/-! # Exact axiom checks for operator attribution -/

#expect_axioms Blanc.V4.Proof.operatorGrant_of_store [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.OperatorHistory.rootStep [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.OperatorHistory.remainsClear [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.operator_granted_since_deployment [propext, Classical.choice, Quot.sound]
