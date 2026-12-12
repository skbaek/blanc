import Blanc.Composition.Uniswap.V4.Proof.IntegrityShell
import AxiomAudit

/-! # Exact axiom audit for row B2e: the lock-write census, the shells' walk, and the shell rules -/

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
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellLock.shellWalk
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.withoutUnlock_lockRestored
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modify_lockRestored
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modify_unlockCalls
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmShellRules_rowB2ef
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.withoutUnlock_entryClear
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modify_entryClear
  [propext, Classical.choice, Quot.sound]
