import Blanc.Uniswap.V4.Proof.SolvencyInProgress
import AxiomAudit

/-!
# The axioms the in-progress solvency theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly `propext`,
`Classical.choice` and `Quot.sound`, by the pinned Jaune's from-scratch walk (`#expect_axioms`,
module `AxiomAudit`), as `TakeFundsAxioms.lean` does for the mid-session theorems. A `sorry`
anywhere under a proof shows here as `sorryAx`.
-/

-- The induction free of the history (`SolvencyTokenProof`, `SolvencyEtherProof`).
#expect_axioms Blanc.V4.Headline.seededFrame_token
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.seededFrame_ether
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.seededBody_token
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.seededBody_ether
  [propext, Classical.choice, Quot.sound]

-- The hash premise, and where the history ends (`SolvencyInProgress`).
#expect_axioms Blanc.V4.Headline.SlotsApart.preApart
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.blockTokenAt_historyEnd
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.blockEtherAt_historyEnd
  [propext, Classical.choice, Quot.sound]

-- The invariant across a block in progress, and where a top-level call's code starts.
#expect_axioms Blanc.V4.Headline.v4_token_block_in_progress
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_ether_block_in_progress
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.transactionStart_token
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.transactionStart_ether
  [propext, Classical.choice, Quot.sound]

-- Solvency where the next transaction's call starts.
#expect_axioms Blanc.V4.Headline.v4_solvent_at_next_call_given_honesty
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_at_next_call_ether
  [propext, Classical.choice, Quot.sound]

-- By the rules (`SolvencyByRulesCallProof`, `SolvencyInProgress`).
#expect_axioms Blanc.V4.Headline.rulesGiveHonesty_over
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.body_everyCallOK
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_token_block_in_progress_by_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_token_at_next_call_by_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_at_next_call_by_rules
  [propext, Classical.choice, Quot.sound]
