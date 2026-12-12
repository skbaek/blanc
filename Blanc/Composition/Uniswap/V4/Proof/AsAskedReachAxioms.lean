import Blanc.Composition.Uniswap.V4.Proof.AsAskedReach
import AxiomAudit

/-! # Exact axiom checks of the reach from a block's call to the frame it ran -/

#expect_axioms Blanc.V4.Proof.delegatecall_spawn_codeAddress [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callcode_spawn_recipient [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ScopeFrame.posm_spawn_route [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.doneAt_not_posm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.RanAt.reached [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.reachCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.reachRootRule [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.call_reached [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.request_reached [propext, Classical.choice, Quot.sound]
