import Blanc.Uniswap.V4.Proof.HistoricalBurnRead
import AxiomAudit

/-! Exact axiom checks for the bytecode reply and its interpretation as a liquidity read. -/

#expect_axioms Blanc.Lift.UniswapV4.PoolManager.ExtsloadReply.extsload_finished [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.ExtsloadReply.extsload_spawn_success [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.ExtsloadReply.extsload_staticcall_reply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnRead_reply [propext, Classical.choice, Quot.sound]
