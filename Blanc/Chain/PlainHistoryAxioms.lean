import Blanc.Chain.PlainHistory
import AxiomAudit

/-! # Exact axiom audit for an account with a nonzero nonce through a history -/

#expect_axioms Blanc.Chain.entered_not_created_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.frame_raw_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.runTop_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.authorizationStep_kept_of_not
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.authorizationLoop_kept_of_not
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepare_kept_of_not
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepared_dep_of_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.topLevel_settlement_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.NonceCode.addBalance
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.NonceCode.foldl
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.destroyAccount_get_ne
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.NonceCode.selfDestruct
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.NonceCode.sweep
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.txSettledState_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.transaction_prepare_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.transaction_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.systemRun_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.stepRun_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.body_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.transactionOperations_noAuth
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.preExecutionOperations_noAuth
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.operations_noAuth
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.blockRun_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.isHistory_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepared_call_nonce
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.nonce_code_at_next_call
  [propext, Classical.choice, Quot.sound]
