import Blanc.Chain.CodelessSpan
import AxiomAudit

/-! # Axiom checks for nonce floors and timestamps across a history -/

#expect_axioms Blanc.Chain.history_bare
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.history_timestamp_le
  [propext, Classical.choice, Quot.sound]
