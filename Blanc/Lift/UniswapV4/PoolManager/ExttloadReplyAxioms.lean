import Blanc.Lift.UniswapV4.PoolManager.ExttloadReply
import AxiomAudit

/-! # Exact axiom checks of the manager's `exttload` reply at any gas -/

#expect_axioms Blanc.Lift.UniswapV4.PoolManager.ExttloadReply.exttload_finished [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.ExttloadReply.exttload_success [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.ExttloadReply.exttload_spawn_success [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.ExttloadReply.exttload_staticcall_reply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.ExttloadReply.exttload_staticcall_word [propext, Classical.choice, Quot.sound]
