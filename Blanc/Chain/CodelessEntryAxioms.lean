import Blanc.Chain.CodelessEntry
import AxiomAudit

/-! # Axiom checks for retained roots of accepted call transactions -/

#expect_axioms Blanc.Chain.transaction_call_execution
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.blockRun_call_execution
  [propext, Classical.choice, Quot.sound]
