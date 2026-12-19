import Blanc.Composition.Lift.UniswapV4.PositionManager.GasCallbackContinue
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTransferItems
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRunCalls
import AxiomAudit

/-!
# The axioms the withdrawal's call-keeping theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly `propext`,
`Classical.choice` and `Quot.sound`, by the pinned Jaune's from-scratch walk (`#expect_axioms`,
module `AxiomAudit`), as `WithdrawalTransferPostAxioms.lean` does for the transfers' post-worlds.
A `sorry` anywhere under a proof shows here as `sorryAx`. The rows cover the TAKE_PAIR finish
chain's call-keeping twins (`GasCallbackContinue.lean`), the site of a run's one call
(`CallKeepSite.lean`), what a run did against what it tried (`TransientKept.lean`), and the take
transfers' item form (`WithdrawalTransferItems.lean`), the complete call-free removal and query
frames, and both complete request traces (`WithdrawalRunCalls.lean`).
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
#expect_axioms Blanc.Chain.call_did_tried
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.NoCodeRunsAs.did_of_tried
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.callItem_of_site
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallItemOf.noCodeRunsAs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.TakeItem.nested
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takeItem_of_transferItem
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.TakeTransfersItems.avoid
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.unnotifiedTakePairTail_of_items
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.notifiedTakePairTail_of_items
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.modifyReturn_finishKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.callerDelta_finishKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.principalJoin_finishKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.positionZero_finishKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.positionNegative_finishKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.modifyZero_successfulCallKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.modifyNegative_successfulCallKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.principal_negative_route_forwardAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.principal_negative_clear_forwardAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.positionNegative_finishKeepsAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.positionNegative_finishAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.modifyNegative_fresh_finishAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.modifyNegative_successfulCallKeepsAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.modifyNegative_successfulCallAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.negativeRouteReservePriced_le
  [propext, Classical.choice]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.negativeRouteChargePriced_le
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.principal_inside_negative_forward_priced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.principal_negative_route_forwardAtPriced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.principal_negative_clear_forwardAtPriced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.positionNegative_finishKeepsAtPriced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.modifyNegative_successfulCallKeepsAtPriced
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.positionFeeEntryMemory_flags
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_negativeModify_settlesWithCreditsKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasModify.negativeModifyBudget_le
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.NegativeModifyCallbackReceiptAt.receipt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.modifyChild_req
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.NoRemovalHook.caller_ne
  [propext, Classical.choice]
#expect_axioms Blanc.V4.Lp.modify_facts
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_negativeModify_settlesWithCreditsKeepsAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_negativeModify_settlesWithCreditsAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawGasFloorAt_bounds
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takePairBodyGas_ge
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.modifyWithin_max
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.pairNeed_ge
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.pairNeed_le
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawGasFloorAt_mono
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawGasFloorAt_pairNeed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ModifyWithin.floor_bounds
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ModifyWithin.budget
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.callback_negativeModify_settleKeepFeesQuietAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.callback_negativeModify_settleKeepFeesQuietKept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.callback_negativeModify_settleKeepFeesAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.callback_negativeModify_settleKeepAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawGasFloorAt_le_false
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.callItem_at_site
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.TakeItem.callAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.WithdrawalCallbackCalls.of_settled
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.callback_negativeModify_settleKeepFeesQuiet
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_zero_finishesCountedKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_negative_finishesCountedKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_zero_runCalls
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_negative_runCalls
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasUnlock.exttload_bodyKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasUnlock.exttload_runKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasUnlock.exttload_callKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_zeroModify_finishCountZeroWithQueries
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_negativeModify_finishCountZeroWithQueries
  [propext, Classical.choice, Quot.sound]
