import Blanc.Uniswap.V4.Proof.IntegrityActionBridge
import AxiomAudit

/-! # Exact axiom audit for row B2f's non-handler actions: the nine bodies and their plug-in -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ActionBodies.body0b
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ActionBodies.body0d
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ActionBodies.body0e
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ActionBodies.body11
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ActionBodies.body12
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ActionBodies.body13
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ActionBodies.body14
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ActionBodies.body15
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ActionBodies.body16
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerEntryActions.burnAndPlainSpecs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.HandlerCallRule.of_head_ne
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnAndPlain_rule
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.SelectorsApart.of_head_ne
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.plain_apart
  [propext, Classical.choice, Quot.sound]
