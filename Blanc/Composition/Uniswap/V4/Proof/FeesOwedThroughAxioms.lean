import Blanc.Composition.Uniswap.V4.Proof.FeesOwedThrough
import AxiomAudit

/-!
# The axioms the fee chain through the transaction reaches

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed:
`propext`, `Classical.choice` and `Quot.sound`, or fewer of them. The check is the pinned Jaune's
from-scratch walk (`#expect_axioms`, module `AxiomAudit`), as `FeesOwedInProgressAxioms.lean` does
for the chain across the block in progress. A `sorry` anywhere under a proof shows here as
`sorryAx`.
-/

-- The history's moments end where the history ends (`FeesOwedThrough`, section 1).
#expect_axioms Blanc.V4.Headline.MomentChain.toLastBlockEnd
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.momentsOnPool_getLast
  [propext, Classical.choice, Quot.sound]

-- The seeds of the transaction's call, and the chain through it (sections 2 and 3).
#expect_axioms Blanc.V4.Headline.attempt_hashedAmong
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.momentsThrough_momentChain
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.momentsThrough_momentChain_as_read
  [propext, Classical.choice, Quot.sound]

-- The fees a liquidity call through the transaction reports (section 4).
#expect_axioms Blanc.V4.Headline.feesReported_eq_lpFeesOwed_through
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.feesReported_eq_lpFeesOwed_of_removal
  [propext, Classical.choice, Quot.sound]
