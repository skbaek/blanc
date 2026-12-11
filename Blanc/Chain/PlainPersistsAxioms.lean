import Blanc.Chain.PlainPersists
import AxiomAudit

/-! # Exact axiom audit for plain accounts and calls to them -/

#expect_axioms Blanc.Chain.MessageOp.step_callSpawnPost
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.step_callSpawnPost
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.codeless_spawn_returns
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.tried_codeless_returns
  [propext, Classical.choice, Quot.sound]
