import Blanc.Uniswap.V4.Proof.WithdrawalTakeSolvencyDebit
import AxiomAudit

/-! # Axiom checks for second-token coverage and actual payment -/

#expect_axioms Blanc.V4.Lp.balance_at_takeTransfer
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.secondTake_credit_funded
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Lp.secondTake_paymentReturns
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
