import Blanc.Uniswap.V4.Proof.FeesOwedProof
import AxiomAudit

/-!
# The axioms the generic fee-chain theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed:
`propext`, `Classical.choice` and `Quot.sound`, or fewer of them. The check is the pinned Jaune's
from-scratch walk (`#expect_axioms`, module `AxiomAudit`), as `SolvencyInProgressAxioms.lean` does
for the in-progress solvency theorems. A `sorry` anywhere under a proof shows here as `sorryAx`.
-/

-- The pool books over any seed list (`FeeAccrualCallBooks`).
#expect_axioms Blanc.V4.Headline.NoSlotCollision.preApart_listed
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.manager_spineWalk
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.frame_poolBooks
  [propext, Classical.choice, Quot.sound]

-- Operation chains over seeds (`FeesOwedMoments`).
#expect_axioms Blanc.V4.Headline.updateSegment_opStep_modify
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.seededFrame_opChain
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.seededRoot_opChain
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.body_opChain
  [propext, Classical.choice, Quot.sound]

-- Chains of moments, and the fee statement over any of them (`FeesOwedProof`).
#expect_axioms Blanc.V4.Headline.MomentChain.append
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.MomentChain.ofOpChain
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.momentsOnPool_momentChain
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.feesOwed_of_momentChain
  [propext, Classical.choice, Quot.sound]
