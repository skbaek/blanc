import Blanc.Chain.NonceSettlement
import AxiomAudit

/-! Exact axiom checks for the nonce bound through top-level and transaction settlement, and at
call starts in the prepared execution. -/

#expect_axioms Blanc.Chain.runTop_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepared_settlement_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.topLevel_settlement_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.txSettledState_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepared_call_starts_nonce_atLeast
  [propext, Classical.choice, Quot.sound]
