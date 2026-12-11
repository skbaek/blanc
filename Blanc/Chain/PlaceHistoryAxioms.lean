import Blanc.Chain.PlaceHistory
import AxiomAudit

/-! # Axiom checks for the history lift of the place carry -/

#expect_axioms Blanc.Chain.PlaceCarry.stepRun_root_checkpoint_storage
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.history_root_carry
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.history_place_carry
  [propext, Classical.choice, Quot.sound]
