import Blanc.Composition.Uniswap.V4.Proof.IntegrityShellReadsHeld
import AxiomAudit

/-! # Exact axiom audit for row B2f: the walk to the handlers' lock reads, and the statement -/

#expect_axioms Blanc.Lift.SFunc.RunPrefix.spineAll_of_tree
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellReadsWalk.dispatch_spineAll
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellReadsWalk.withoutUnlock_held
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.ShellReadsWalk.callback_fromManager
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.withoutUnlockReadsHeld
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callbackReadsFromManager
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.lockerIsAtHandlerReads
  [propext, Classical.choice, Quot.sound]
