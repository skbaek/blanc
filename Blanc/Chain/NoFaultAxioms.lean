import Blanc.Chain.NoFault
import AxiomAudit

/-! # Exact axiom audit for the no-fault theorems -/

#expect_axioms Blanc.Chain.runPrecompile_ne_error
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.step_spawn_transfer_ok
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.runFueled_ne_error
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.run_ne_error
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.spawnedChild_returns_of
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.spawnedChildReturns
  [propext, Classical.choice, Quot.sound]
