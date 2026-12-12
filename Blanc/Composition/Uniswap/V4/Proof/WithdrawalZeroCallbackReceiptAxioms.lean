import Blanc.Composition.Uniswap.V4.Proof.WithdrawalZeroCallbackReceipt
import AxiomAudit

/-! # Exact axiom audit for the fee-only callback receipt -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.callback_zeroModify_settlesWithCreditsKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.zeroModifyReply_checks
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ZeroModifyContinuation.owed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.callback_zeroModify_settleQuiet
  [propext, Classical.choice, Quot.sound]
