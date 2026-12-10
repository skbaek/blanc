import Blanc.Uniswap.V4.Proof.WithdrawalRequestEnvelope
import AxiomAudit

/-! # Axiom checks for the actual withdrawal request and callback -/

#expect_axioms Blanc.V4.Headline.withdrawalCallback_removal_unique
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalRequest_encloses_callback
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawal_ownCall_kept_eq_executionDid
  [propext, Classical.choice, Quot.sound]
