import Blanc.Uniswap.V4.Proof.SolvencyInProgressCall
import AxiomAudit

/-!
# The axioms the in-progress solvency theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed:
`propext`, `Classical.choice` and `Quot.sound`, or fewer of them. The check is the pinned Jaune's
from-scratch walk (`#expect_axioms`, module `AxiomAudit`), as `TakeFundsAxioms.lean` does for the
mid-session theorems. A `sorry` anywhere under a proof shows here as `sorryAx`.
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

-- A place reached in a frame in progress (`Blanc.Chain.FrameInProgress`, `SolvencyInProgressCall`).
#expect_axioms Blanc.Chain.spawn_entry_words
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.keeping_never_tried
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.ReachedOutside.steps_tried
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.reachedOutside_locked
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.reachedOutside_everyCallOK
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.reachedOutside_token
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.reachedOutside_ether
  [propext, Classical.choice, Quot.sound]

-- Solvency where a call of unknown fate starts in the next transaction.
#expect_axioms Blanc.V4.Headline.v4_token_at_reached_by_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_at_reached_by_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_ether_at_reached
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_at_reached_ether
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_in_next_transaction_by_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_in_next_transaction_ether
  [propext, Classical.choice, Quot.sound]

-- The block-level facts a consumer starts from (`Blanc.Chain.HistoryInProgress`).
#expect_axioms Blanc.Chain.operationsSoFar_facts
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.transaction_prepare_total
  [propext, Classical.choice, Quot.sound]
