import Blanc.Composition.Uniswap.V4.Proof.WithdrawalBooksCovered
import AxiomAudit

/-!
# The axioms the withdrawal's book conditions reach

Each row fails this file's elaboration unless the named proof reaches exactly `propext`,
`Classical.choice` and `Quot.sound`, by the pinned Jaune's from-scratch walk (`#expect_axioms`,
module `AxiomAudit`), as `WithdrawalExactAxioms.lean` does for the exactness theorems. A `sorry`
anywhere under a proof shows here as `sorryAx`.
-/

#expect_axioms Blanc.V4.positionBooked_of_relOn
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.LockFactsOn.count_zero
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.LockFactsOn.delta_word_zero
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.modifyOwed_of_booked
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.tickFacts_of_booked
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.modify_aligned
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takeKey_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takeKeys_apart
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.callbackWorld_delta_clear
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.callbackWorld_count_clear
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.owed_lt_of_solvent
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.NegativeModifyCore.imp
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.negativeModifyCore_of_booked
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.negativeModifyCore_of_books
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ZeroModifyContinuation.books
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.zeroModifyBooks_of_booked
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.zeroModifyBooks_of_books
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.owed_lt_of_covered
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.negativeModifyCore_of_covered
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.zeroModifyBooks_of_covered
  [propext, Classical.choice, Quot.sound]
