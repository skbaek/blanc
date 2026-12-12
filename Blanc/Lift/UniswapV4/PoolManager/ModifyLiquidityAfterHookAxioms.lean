import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityAfterHook
import AxiomAudit

#expect_axioms Blanc.Lift.UniswapV4.PoolManager.liquidity_afterCall_returnsB
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.liquidity_afterCall_returns
  [propext, Classical.choice, Quot.sound]
