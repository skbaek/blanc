import Blanc.Composition.Uniswap.V4.Proof.IntegrityBurnBridge
import AxiomAudit

/-! # Exact axiom audit for row B2f's burn bridge: the lock-read census and the burn's obligations -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerLockSites.tload_site
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerLockSites.burn_tload_site
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurn.burnFrontAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify.burnWalkAt
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurn.burnFront
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.guard_lockerPasses
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burn_checked
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burn_hCall
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burn_hLiq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerKit.SendsSafe.of_window
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerKit.SAhead.staticcallSafe
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerFmp.liquidityS
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.selectors_ne_of_head
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.HandlerCallRule.of_head_ne
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.handlerCallRule_sendsSafe
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.HandlerCallRule.of_head_b1
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnStore_clauses
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.burnSubStore_clauses
  [propext, Classical.choice, Quot.sound]
