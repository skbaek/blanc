import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRequestReceipts
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalFundedRun
import AxiomAudit

/-! # Axiom checks for the actual withdrawal request and callback -/

#expect_axioms Blanc.V4.Headline.withdrawalCallback_removal_unique
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalRequest_encloses_callback
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawal_ownCall_kept_eq_executionDid
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalRequest_encloses_callbackWith
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalRequest_paidAsOwedAt
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.Lp.lockedForRemovals_of_unique
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalCallback_removal_after
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalCallback_firstOK_after
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalCallback_committedRemoval_after
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.withdrawalUntil_negative_fundedExact
  [propext, Classical.choice, Quot.sound]
