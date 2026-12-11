import Blanc.Chain.PlaceVisits
import AxiomAudit

/-! # Axiom checks for the place carry at every visit -/

#expect_axioms Blanc.Chain.PlaceCarry.child_start_words
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.visits_place
  [propext, Classical.choice, Quot.sound]
