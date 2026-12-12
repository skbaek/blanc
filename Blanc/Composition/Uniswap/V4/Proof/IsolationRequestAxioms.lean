import Blanc.Composition.Uniswap.V4.Proof.IsolationRequest
import AxiomAudit

/-! # Exact axiom checks of the record carry and the request-isolation package -/

#expect_axioms Blanc.V4.Proof.recordCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.recordChild [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_recFrm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.withoutUnlock_recFrm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modify_recFrm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.action_prefix_posWords [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.request_isolated_own [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.request_isolated [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posm_sparesRecord_off_requests [propext, Classical.choice, Quot.sound]
