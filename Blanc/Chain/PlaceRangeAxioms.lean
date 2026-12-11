import Blanc.Chain.PlaceRange
import AxiomAudit

/-! # Axiom checks for the place carry over a range of blocks and the visited frames -/

#expect_axioms Blanc.Chain.PlaceCarry.spine_child_visit
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.spine_child_call
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.visitIn_child
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.history_place_carry_range
  [propext, Classical.choice, Quot.sound]
