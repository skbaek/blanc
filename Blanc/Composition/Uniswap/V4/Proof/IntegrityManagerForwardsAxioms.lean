import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerForwards
import AxiomAudit

/-! # Exact axiom checks of H-fwd: the manager forwards the unlock data -/

#expect_axioms Blanc.Lift.UniswapV4.PoolManager.UnlockForward.managerFrame_unlock_forwarded
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.UnlockForward.managerFrame_spawn_rows
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PoolManager.UnlockForward.managerFrame_callback_forwarded
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.forwardedCalldata_unlockRequest
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.frame_triedForwards
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerForwardsInSpan
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerForwards
  [propext, Classical.choice, Quot.sound]
