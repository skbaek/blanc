import Blanc.Composition.Uniswap.V4.Proof.IntegrityBridgeIncDec
import AxiomAudit

/-! # Exact axiom audit for row B2f's increase/decrease bridge -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.tload_ret_site
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.modify295
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.validate296
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.decreaseWalk
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDec.increaseWalk
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.HandlerCallRule.of_head_d8
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SFunc.RunPrefix.sahead_of_quiet
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.noStore_clauses
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.decrease_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.increase_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.decreaseSpec
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.increaseSpec
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerMemKeep.SAhead.staticOverMem
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerDeltasReads.slot0S
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerDeltasReads.deltaS
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas.deltasWalk
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec.deltasSpec
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.deltas_rules
  [propext, Classical.choice, Quot.sound]
