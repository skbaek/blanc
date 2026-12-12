import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnAmount
import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurnCall
import AxiomAudit

/-! Exact axiom checks for the read and the continuation through the burn's stores. -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerKit.ToBoundary.store
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurn.burnTokenS
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurn.burnFrontOrdered
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurn.burnFrontWith
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurn.burnFrontAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall.burnLiquidityExact
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnRead_exact [propext, Classical.choice, Quot.sound]
