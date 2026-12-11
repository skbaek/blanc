import Blanc.Uniswap.V4.Proof.FeesOwedReadsPool
import Blanc.Uniswap.V4.Proof.FeesOwedSnapshot
import AxiomAudit

/-!
# The axioms the call-view bridges of the fee chain reach

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed:
`propext`, `Classical.choice` and `Quot.sound`, or fewer of them. The check is the pinned Jaune's
from-scratch walk (`#expect_axioms`, module `AxiomAudit`), as `FeesOwedInProgressAxioms.lean` does
for the chain across the block in progress. A `sorry` anywhere under a proof shows here as
`sorryAx`.
-/

-- Where a call to the manager reads the pool, on the frame's spine (`FeesOwedReadsPool`).
#expect_axioms Blanc.V4.Proof.readsPoolIn_eq_nodeWorldN
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.readsPoolIn_eq_entry
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.readsPoolIn_eq_liquidityUpdateNode
  [propext, Classical.choice, Quot.sound]

-- A position's snapshot across operations that leave it alone (`FeesOwedSnapshot`).
#expect_axioms Blanc.V4.Headline.OpStep.position_untouched
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.OpChain.position_untouched
  [propext, Classical.choice, Quot.sound]
