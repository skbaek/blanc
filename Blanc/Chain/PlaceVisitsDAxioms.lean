import Blanc.Chain.PlaceVisitsD
import AxiomAudit

/-! # Axiom checks for the place carry at every visit, `SELFDESTRUCT` allowed -/

#expect_axioms Blanc.Chain.PlaceCarry.visits_placeD
  [propext, Classical.choice, Quot.sound]
