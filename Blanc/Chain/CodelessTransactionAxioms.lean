import Blanc.Chain.CodelessTransaction
import AxiomAudit

/-! # Axiom checks for codeless-account transaction and system-call facts -/

#expect_axioms Blanc.Chain.transaction_prepare_bare
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.transaction_bare
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.systemRun_bare
  [propext, Classical.choice, Quot.sound]
