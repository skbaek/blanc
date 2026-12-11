import Blanc.Chain.PlaceCarry
import AxiomAudit

/-! # Axiom checks for the place carry of one account's storage words -/

#expect_axioms Blanc.Chain.PlaceCarry.PlaceRules.spineCarry
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.place_carry_frame
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.place_carry_root
  [propext, Classical.choice, Quot.sound]
