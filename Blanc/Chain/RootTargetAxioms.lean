import Blanc.Chain.RootTarget
import AxiomAudit

/-! Exact axiom checks for prepared transaction and recorded body call targets. -/

#expect_axioms Blanc.Chain.transaction_prepared_target
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.body_recorded_target
  [propext, Classical.choice, Quot.sound]
