import Blanc.Chain.CodelessCount
import AxiomAudit

/-! # Axiom checks for the caller count of recorded roots -/

#expect_axioms Blanc.Chain.sentCount_pos_of_mem
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.sentCount_unique
  [propext, Classical.choice, Quot.sound]
