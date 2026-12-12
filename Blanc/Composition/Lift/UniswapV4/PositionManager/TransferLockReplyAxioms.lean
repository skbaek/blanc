import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferLockReply
import AxiomAudit

/-! # Exact axiom check of the transfer guard's lock reply -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.TransferLockReply.lockReply_word [propext, Classical.choice, Quot.sound]
