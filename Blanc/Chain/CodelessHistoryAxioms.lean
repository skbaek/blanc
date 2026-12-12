import Blanc.Chain.CodelessHistory
import AxiomAudit

/-! # Axiom checks for a codeless account through a top-level message -/

#expect_axioms Blanc.Chain.prepare_noDelegation
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.txSettledState_bare
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.topLevel_settlement_bare
  [propext, Classical.choice, Quot.sound]
