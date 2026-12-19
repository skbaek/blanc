import Blanc.Chain.ForkHistory
import AxiomAudit

/-! # Exact axiom audit for the fork interface and code persistence from a history's start -/

#expect_axioms Blanc.Chain.mainnet_activation_forks
  []
#expect_axioms Blanc.Chain.historyFork_of_mem
  [propext]
#expect_axioms Blanc.Chain.mainnet_forkAt_mem
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.History.mainnet_forksSatisfy
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.body_code_noDeletion
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.blockRun_code_noDeletion
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.isHistory_code_from_start
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_code_from_start
  [propext, Classical.choice, Quot.sound]
