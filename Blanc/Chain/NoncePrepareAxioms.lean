import Blanc.Chain.NoncePrepare
import AxiomAudit

/-! Exact axiom checks for EIP-7702 authorization and native message preparation. -/

#expect_axioms Blanc.Chain.authorizationStep_nonceAdvancesOrKept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.authorizationLoop_nonceAdvancesOrKept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.applyAuthorizations_nonceAdvancesOrKept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.topLevel_prepare_nonceAdvancesOrKept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.prepare_call_code_of_plain_checkpoint
  [propext, Classical.choice, Quot.sound]
