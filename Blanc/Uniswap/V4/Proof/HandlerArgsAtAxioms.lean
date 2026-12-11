import Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt
import AxiomAudit

/-! # Axiom audit for the identity lemmas: the handlers' `modifyLiquidity` call data from their arguments -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.modify295L [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.modify295 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.decreaseWalkL [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.increaseWalkL [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.decreaseWalk [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.increaseWalk [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas.deltasWalkL [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas.deltasWalk [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.mintFrontAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMint.mintFront [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintCallL [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMintCall.mintCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt.decreaseSpecArgs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt.increaseSpecArgs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt.deltasSpecArgs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt.mintWalkAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt.mintSpecArgs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt.incDecArgs_liq [propext, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerArgsAt.mintArgs_liq [propext, Quot.sound]
