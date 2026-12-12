import Blanc.Composition.Uniswap.V4.Proof.ConductWalkRequests
import AxiomAudit

/-! # Axiom audit for W2 (`PosmRequestsName`), the request slices and the handlers at their token -/

#expect_axioms Blanc.V4.Proof.posm_requests_name [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_slices [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.withoutUnlock_slices [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callbackCount_request [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.wuCount_request [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.tokSpecs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrameAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrameOkAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.burnSpecAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerSpecsAt.increaseSpecAt [propext, Classical.choice, Quot.sound]
