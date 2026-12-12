import Blanc.Composition.Lift.UniswapV4.PositionManager.HandlerBurnSuccess
import AxiomAudit

/-! Exact axioms of the successful burn call in a finished frame. -/

#expect_axioms Blanc.Lift.call_run_words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.UniswapV4.PositionManager.HandlerBurnCall.burnCall_success
  [propext, Classical.choice, Quot.sound]
