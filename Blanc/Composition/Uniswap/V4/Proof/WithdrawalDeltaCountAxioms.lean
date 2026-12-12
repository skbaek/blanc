import Blanc.Composition.Uniswap.V4.Proof.WithdrawalDeltaCount
import AxiomAudit

/-!
# The axioms the delta-count theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly `propext`,
`Classical.choice` and `Quot.sound`, by the pinned Jaune's from-scratch walk (`#expect_axioms`,
module `AxiomAudit`), as `WithdrawalTransferPostAxioms.lean` does for the transfers' post-worlds.
A `sorry` anywhere under a proof shows here as `sorryAx`.
-/

#expect_axioms Blanc.V4.Headline.nonzeroDeltas_of_delta_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.seededFrame_books
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.reachedOutside_books
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.call_books_kept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.callDone_books_kept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.CountBooks.count_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.call_count_kept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.callDone_count_kept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takeTransferReturn_count
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.take_count_post
  [propext, Classical.choice, Quot.sound]
