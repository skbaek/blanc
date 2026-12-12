import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinZero
import AxiomAudit

/-! # Axiom audit for the withdrawal join at the amount zero (fee collection) -/

#expect_axioms Blanc.V4.Lp.zeroModifyBooks_returns [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ZeroModifyBooks.exact [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.pair_finishZeroRemovalFunded [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.owed_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.zeroRemoval_fundedAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_zero_fundedExactOfBooks [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_join_of_frame_books_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.withdrawal_join_of_frame_books_any [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.principal_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.minima_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.principal_callbackWorld [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.minima_of_minimaMet [propext, Classical.choice, Quot.sound]
