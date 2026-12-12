import Blanc.Composition.Uniswap.V4.Proof.IntegrityRequestPosition
import AxiomAudit

/-! Exact axiom budgets for the same-round handler position proofs. -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerPositionRead.PosmCallAtGuard.read
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerPositionRead.PosmCallAtGuard.atGuard
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerSlippageWalks.increaseWalkAtGuard
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerSlippageWalks.decreaseWalkAtGuard
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerDeltasReads.slot0Keeping
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerDeltasReads.deltaKeeping
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas.deltasWalkAtGuard
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.positionNamed_posmCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestPositionCall_atGuard [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestPosition_increaseSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestPosition_decreaseSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestPosition_deltasSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerModifyCall.encode310
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurn.burnFrontAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify.burnWalkAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestPosition_burnSpec [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestPositionWalk [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerPositionRead.PosmCallAtGuard.hashedKey [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.poolKeyPre_hashed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestPositionHashed [propext, Classical.choice, Quot.sound]
