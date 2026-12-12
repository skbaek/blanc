import Blanc.Chain.PlaceJoint
import AxiomAudit

/-! # Axiom checks for the place carry with a state predicate carried root by root -/

#expect_axioms Blanc.Chain.PlaceCarry.history_place_carry_joint
  [propext, Classical.choice, Quot.sound]
