import Blanc.Composition.Uniswap.V4.Proof.HistoricalBurnWalk
import AxiomAudit

/-! Exact axiom checks for the burn's query construction and liquidity read. -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerFmp.positionVWorld [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerFmp.liquidityQueryPrefixS [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerFmp.liquidityReplyS [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnRead_protectedReply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnLiquidityReadS [propext, Classical.choice, Quot.sound]
