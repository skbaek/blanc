import Blanc.Chain.CodelessBody
import AxiomAudit

/-! # Axiom checks for the recorded-body and block codeless-account facts -/

#expect_axioms Blanc.Chain.stepRun_bare
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.body_bare
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.blockRun_bare
  [propext, Classical.choice, Quot.sound]
