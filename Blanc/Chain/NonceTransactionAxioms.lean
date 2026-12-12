import Blanc.Chain.NonceTransaction
import AxiomAudit

/-! Exact axiom checks for nonce monotonicity and plain roots of native messages. -/

#expect_axioms Blanc.Chain.transaction_prepare_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.transaction_prepare_nonceAdvancesOrKeptAs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.topLevel_prepare_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepared_call_starts_of_plain_checkpoint
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepared_call_starts_transaction_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepared_call_starts_transaction_nonceAdvancesOrPlain
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.transaction_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.transaction_nonceAdvancesOrPlain
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.systemRun_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.systemRun_plain_root
  [propext, Classical.choice, Quot.sound]
