import Blanc.Lift.UniswapV4.PositionManager.GasCallbackContinue
import Blanc.Lift.CallKeepRun
import AxiomAudit

/-!
# The axioms the withdrawal's call-keeping theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly `propext`,
`Classical.choice` and `Quot.sound`, by the pinned Jaune's from-scratch walk (`#expect_axioms`,
module `AxiomAudit`), as `WithdrawalTransferPostAxioms.lean` does for the transfers' post-worlds.
A `sorry` anywhere under a proof shows here as `sorryAx`. The rows cover the TAKE_PAIR finish
chain's call-keeping twins and the unnotified removal callback's (`GasCallbackContinue.lean`),
the originals reproved as their projections, and `ReachKeeps.settledRan` (`CallKeepRun.lean`).
-/

#expect_axioms Blanc.Lift.ReachKeeps.settledRan
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_unnotifiedToTakePairKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_equalModifyWordsToTakePairKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_negativeModify_finishCountZeroKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_zeroModifyToTakePairWithCreditsKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_zeroModify_finishCountZeroKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_decodeAndReturnKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_decodeAndReturn_countZeroKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_finishCallbackKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_finishCallbackWithMiddleKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_finishCallback_countZeroKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_finishFromPrefixAny
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_finishFromPrefixKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_finishFromPrefix_countZeroKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_returnAfterLoopKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_unnotifiedToTakePair
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_negativeModify_finishCountZero
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_zeroModify_finishCountZero
  [propext, Classical.choice, Quot.sound]
