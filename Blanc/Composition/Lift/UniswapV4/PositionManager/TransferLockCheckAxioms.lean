import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferLockCheck
import AxiomAudit

/-! # Exact axiom check of the transfer guard's lock binding -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.TransferWalk.lockCheckLocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.TransferWalk.transferFrom_bodyLocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.TransferWalk.safeTransferFrom_bodyLocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.TransferWalk.safeTransferFromData_bodyLocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.TransferWalk.transfer_frameLocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.TransferWalk.lockedAt_iff [propext, Classical.choice, Quot.sound]
