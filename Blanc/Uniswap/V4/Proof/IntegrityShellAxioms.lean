import Blanc.Uniswap.V4.Proof.IntegrityShell
import AxiomAudit

/-! # Exact axiom audit for row B2e's lock-write census and the callback's restored lock -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellSites.arm_tstoreSites
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.locker_constant_of_noTStore
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_noTStore
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_locker_constant
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_lockRestored
  [propext, Classical.choice, Quot.sound]
