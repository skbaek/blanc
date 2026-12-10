import Blanc.Chain.CodePersists
import AxiomAudit

/-! # Exact axiom audit for code persistence under the forks after Cancun -/

#expect_axioms Blanc.Chain.step_cp
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.settle_createdAccounts
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.precompile_trail
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.enterWith_createdAccounts
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.enterWith_done_createdAccounts
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.entered_not_created
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.resumeCaller_createdAccounts
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.resumeCaller_exit_cp
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.frame_raw_cancun
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.spine_keep_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepare_created_noStateGas
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.topLevel_settlement_code_cancun
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.transaction_code_cancun
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.systemRun_code_cancun
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.stepRun_code_cancun
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.codePersistsFork_of_mem
  [propext]
#expect_axioms Blanc.Chain.body_code_cancun
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.blockRun_code_cancun
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.isHistory_code_cancun
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_code_cancun
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.blockInProgress_code_cancun
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepared_call_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.code_at_next_call
  [propext, Classical.choice, Quot.sound]
