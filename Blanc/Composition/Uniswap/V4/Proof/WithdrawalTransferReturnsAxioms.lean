import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTransferReturnsTail
import AxiomAudit

/-! # Axiom checks for the delta-preserving withdrawal tails -/

#expect_axioms Blanc.V4.Lp.transferReturn_of_returnsWithin
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.PaymentReturns.ether
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.PaymentReturns.token
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.TakeItem.returnsWithin
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takeTransfer_of_returnsWithin
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takePairCredit_of_deltas
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takePairStage_of_returns
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takeTransferReturn_unlocked
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.TakeReturnsWithin.countPost
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.TakeReturnsWithin.firstPost
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.TakeTransfersReturn.posts
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.unnotifiedTakePairTail_of_returns
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.notifiedTakePairTail_of_returns
  [propext, Classical.choice, Quot.sound]
