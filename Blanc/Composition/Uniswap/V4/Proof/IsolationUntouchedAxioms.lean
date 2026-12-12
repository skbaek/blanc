import Blanc.Composition.Uniswap.V4.Proof.IsolationUntouched
import AxiomAudit

/-! # Exact axiom audit for WP5 part (ii): the untouched carry -/

#expect_axioms Blanc.Chain.CallView.mem_everywhere_append [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.mem_everywhere_of_everywhereBy [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.mem_everywhere_did_of_node [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackArm_fromManager [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrame_fromManager [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_spawnsFromManager [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.QuietFrm.posm_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.QuietFrm.locker_call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.untouchedCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.untouched_below [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.untouched_ops [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.untouched_liquidityCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.shell_untouched_liquidityCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.withoutUnlock_untouched_liquidityCall [propext, Classical.choice, Quot.sound]
