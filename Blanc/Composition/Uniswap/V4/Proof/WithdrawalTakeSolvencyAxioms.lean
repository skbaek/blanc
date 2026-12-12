import Blanc.Composition.Uniswap.V4.Proof.WithdrawalReachedChild
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallbackReceipts
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalFundedGrants
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalUsdcLayout
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCommittedTakes
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPaymentReceipts
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRemovalCallback
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalSubscriberSolvency
import AxiomAudit

/-! # Axiom checks for second-token coverage and actual payment -/

#expect_axioms Blanc.V4.Lp.balance_at_takeTransfer
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.secondTake_paymentReturns
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.takeCredit_funded
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.takePaymentReturns
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.tokenTake_returnsWithin
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.FirstPaysOut.distinct
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.FirstPaysOut.apart
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.takePair_openCount
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.firstTokenTake_countPost
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.firstPayment_tokenState
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.firstPayment_done_tokenState
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.firstPayment_keeps_secondToken
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.takePostedWorld_debit
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.firstDebit_keeps_secondToken
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.paymentEntry_words
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.firstTake_keeps_secondToken
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.payment_mem_kept_ownCalls
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.payment_mem_withdrawalAttempt
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.TokenPaysOut.at_raw_payment
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.EtherPaysOut.at_raw_payment
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.ownCalls_append'
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.payment_at_reached_site
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.payment_at_reached_site_world
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.payment_in_parent
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.takeReturn_result
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.firstEtherTake_with_coverage
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.secondTokenTake_returnsWithin
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.ReachedPayment.of_prefix
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.takePayment_reply_width
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.firstEtherTake_returnsWithin
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.takePair_finishFromPrefix_countZeroWithQueries
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.secondTokenTake_countPost
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.takePosted_countEvidence
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.firstEtherTake_countPost
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.pair_finishTakePair
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.takeSpawn_isManagerCall
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.KeepsRulesInside.at_payment
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.FirstPaysOut.answersAt
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.pair_finishTakePairKeptAtOfSeen
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.EtherTokenPaymentSitesAt.of_reached
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.pair_finishRemovalKeptOfSeen
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.EtherTokenPaymentSites.of_reached
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.unsubscribe_keeps_tokenState
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.unsubscribe_stores_keep_tokenState
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.unsubscribe_site_tokenState
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.unsubscribe_stores_of_observations
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.unsubscribe_site_of_observations
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.removal_tokenState
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.negativeRemoval_keeps_tokenState
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.pair_finishRemoval
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.paysEther_of_takeTransferCall
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.tokenRole_of_takeTransferCall
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.paysToken_of_take
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.etherTake_committedReceipt
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.tokenTake_committedReceipt
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.paidAmounts_pair
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.TokenPaysOut.reached
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.paidAsOwedAt_pair
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.negativeRemoval_keeps_etherState
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.firstEtherTake_funded
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.negativeRemoval_etherFunds
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.CallView.caller_of_mem_calls_tried
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.ownerTakes_of_removalRows
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.committedTakes_of_removalRows
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalCallback_committedTakes
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.usdc_unsubscribe_readLayout
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.usdc_removal_readLayout
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.usdc_unsubscribe_stores
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.usdc_negativeRemoval_keeps_tokenState
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalCallback_removalAndTakes
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.removalExact_at_reply
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.WithdrawalCallbackRows.of_settled
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalCallback_removalAndTakesWith
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.ownerRows_paid
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalCallback_paidAsOwedAtWith
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalCallback_paidAsOwedAt_of_funded
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.reachedPayment_of_take
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.WithdrawalFundedCalls.forgetFloors
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.funded_take_grants
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalCallback_takeRecipient
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.withdrawalCallback_rowsRecipient
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Headline.Lp.posmKept_of_callFreeRemoval
  [propext, Classical.choice, Quot.sound]
