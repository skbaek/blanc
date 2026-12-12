import Blanc.Lift.GasWalkPriced
import Blanc.Lift.UniswapV4.PoolManager.GasUnlock
import Blanc.Lift.UniswapV4.PositionManager.GasCallback
import AxiomAudit

/-!
# The axioms the warm-address call steps reach

Each row fails this file's elaboration unless the named proof reaches exactly the listed axioms,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). The rows cover
the address-warmth moves and the warm-callee call steps (`GasWalkPriced.lean`), and the
manager's `unlockCallback` `CALL` on a warm caller (`GasUnlock.lean`), and the position
manager's `modifyLiquidity` `CALL` on a warm manager (`GasCallback.lean`).
-/

#expect_axioms Blanc.Lift.CallFreePrefix.warmAddr
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Reach.warmAddr
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Sh.warmAddr
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.accessCost_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Sh.call_step_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Sh.staticcall_step_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.callCheckpoint_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.callCheckpoint_callee_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasUnlock.callbackChild_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasUnlock.callbackChild_gas_ge_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasUnlock.call_step_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.GasUnlock.to_callback_call_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.call_step_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.to_modify_call_paid_warm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.modifyChild_gas_ge_warm
  [propext, Classical.choice, Quot.sound]
