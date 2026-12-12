import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPayoutKeeps
import AxiomAudit

/-! # Axiom audit for the payout's carry from the removal to the returned world

Rows for the carry-threading twins along the walk (the TAKE_PAIR finish, the callback's removal
finish, the per-site funded runs and the request's funded exact runs) and for the three
`withdrawal_payout_keeps` results.
-/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_finishFromPrefix_countZeroFinalWithQueries [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasUnlock.unlock_successfulCallKeepsAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.modifyLiquidities_successfulRunKeepsAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ReachedUnlock.actual [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.OwnerUnlock.finish [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_finishesWithUnlock [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_finishesWithCallbackKeepsTo [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.Req.ownerTakes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_finishFromPrefix_countZeroFinalWithQueriesAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.pair_finishTakePairKeptAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.pair_finishTakePairKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.posm_takesAfterRemoval [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.posm_ownerRemoves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.pair_finishRemovalKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.pair_finishZeroRemovalKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.negativeRemoval_fundedAtKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_negative_fundedExactOfBooksKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.zeroRemoval_fundedAtKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_zero_fundedExactOfBooksKept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.ReturnsTo.world_unique [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawalCallback_rows_after [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_payout_keeps_of_records [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_payout_keeps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_payout_keeps_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_payout_keeps_any [propext, Classical.choice, Quot.sound]
