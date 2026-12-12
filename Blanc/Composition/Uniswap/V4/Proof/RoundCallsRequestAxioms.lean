import Blanc.Composition.Uniswap.V4.Proof.RoundCallWalk
import Blanc.Composition.Uniswap.V4.Proof.RoundCallPacketAxioms
import AxiomAudit

/-! # Axiom audit for the liquidity round's call (`LiquidityRoundCalls`) -/

#expect_axioms Blanc.Lift.Ends.of_tree [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Ends.call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.LoopSpecG.ofR [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.loopHeadG [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerEntry.loopWalkG [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrameF [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.CallbackActions.callbackFrameOkF [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.RoundCallsRequest.ends_callData [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.RoundCallsRequest.roundSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.RoundCallsRequest.roundCalled_withoutUnlock [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.RoundCallsRequest.roundCalled_callback [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.RoundCallsRequest.liquidityRoundCalls_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.RoundCallsRequest.roundNWalk [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.RoundCallsRequest.liquidityRoundCalls [propext, Classical.choice, Quot.sound]
