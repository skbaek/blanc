import Blanc.Uniswap.V4.Proof.IntegrityModifyCalls
import AxiomAudit

/-! # Exact axiom audit for row B2f's `ModifyCallsApart`: the `modifyLiquidities` frame walked to
its `unlock` call with memory, the discharge, and rows B2e/B2f under the handlers' static spawns -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.byteAt_word_under
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.size_pos
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.modifyArm
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.modifyFrame
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modifyCallsApart
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmHandlerRules_rowB2ef_of_statics
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmFrameRules_rowB2ef_of_statics
  [propext, Classical.choice, Quot.sound]
