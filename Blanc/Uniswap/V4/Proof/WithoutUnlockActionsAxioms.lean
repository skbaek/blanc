import Blanc.Lift.UniswapV4.PositionManager.WithoutUnlockActions
import AxiomAudit

/-! # Exact axiom checks of the without-unlock entry's request-bounded walk -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.WithoutUnlockActions.withoutUnlockArmOk
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.WithoutUnlockActions.withoutUnlockFrameOk
  [propext, Classical.choice, Quot.sound]
