import Blanc.Composition.Uniswap.V4.Proof.FeesOwedInProgress
import Blanc.Composition.Uniswap.V4.Proof.FeesOwedRemovalPlace
import Blanc.Composition.Uniswap.V4.Proof.FeesOwedReplyBridges
import AxiomAudit

/-!
# The axioms the fee chain in a block in progress reaches

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed:
`propext`, `Classical.choice` and `Quot.sound`, or fewer of them. The check is the pinned Jaune's
from-scratch walk (`#expect_axioms`, module `AxiomAudit`), as `FeesOwedChainAxioms.lean` does for
the generic fee chain. A `sorry` anywhere under a proof shows here as `sorryAx`.
-/

-- The books where the history ends, and the chain across the block in progress
-- (`FeesOwedInProgress`).
#expect_axioms Blanc.V4.Headline.relOn_historyEnd
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.didSoFar_opChain
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.didSoFar_opChain_of_slotsApart
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.didSoFar_opChain_as_read
  [propext, Classical.choice, Quot.sound]

-- The removal among the moments through the transaction (`FeesOwedRemovalPlace`).
#expect_axioms Blanc.V4.Headline.removal_in_momentsThrough
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.removal_place_of_liquidityCall
  [propext, Classical.choice, Quot.sound]

-- The fees reported, in the integrity headlines' terms (`FeesOwedReplyBridges`).
#expect_axioms Blanc.V4.Headline.Lp.feesOwed_eq_feesOwed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.not_hookMayAdjust_of_noShare
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.not_hookMayAdjust_of_removal
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.feesReported_eq_lpFeesOwed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.feesReported_eq_lpFeesOwed_of_chain
  [propext, Classical.choice, Quot.sound]
