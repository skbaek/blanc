import Blanc.Composition.Uniswap.V4.Proof.IntegrityUnlockForwards
import AxiomAudit

/-! # Exact axiom audit for row B2e's H-unlock: the `modifyLiquidities` frame walked to its `unlock`
call with the data it sends, the plain request's window, and `PosmUnlockForwards` -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.and_mask32
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.size_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Memory.read_write_take
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.read_window
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.unlockHead_of_sends
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.ahead_spawn_mono
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.modifyFrameSends
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unlockWindow_actionsRequest
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmUnlockForwards
  [propext, Classical.choice, Quot.sound]
