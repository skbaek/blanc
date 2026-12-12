import Blanc.Composition.Uniswap.V4.Proof.IntegrityHandlerRules
import AxiomAudit

/-! # Exact axiom audit for rows B2e/B2f: the shells walked to the action loop, the modify frame's
store freedom, every action's walk at the frame obligations, and the rows -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellLoop.allSpecs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellLoop.withoutUnlockFrame
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellLoop.callbackFrame
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.storesOf
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.frameSpecs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestAhead
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.handlerStaticSpawnsSafe
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.handlersSendNoUnlock
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmHandlerRules_rowB2ef
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmFrameRules_rowB2ef
  [propext, Classical.choice, Quot.sound]
