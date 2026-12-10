import Blanc.Uniswap.V4.Proof.TakeFunds
import AxiomAudit

/-!
# The axioms the mid-session solvency theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly `propext`,
`Classical.choice` and `Quot.sound`, by the pinned Jaune's from-scratch walk (`#expect_axioms`,
module `AxiomAudit`), as `HeadlineAxioms.lean` does for the proved statements. A `sorry` anywhere
under a proof shows here as `sorryAx`.
-/

-- The invariant along the calls of a later block (`SolvencyEtherProof`, `SolvencyTokenProof`).
#expect_axioms Blanc.V4.Headline.v4_ether_along_calls
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_token_along_calls
  [propext, Classical.choice, Quot.sound]

-- The invariant, and solvency, at a call inside a session (`SolvencyMidSession`).
#expect_axioms Blanc.V4.Headline.v4_ether_in_session
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_token_in_session
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_token_in_session_by_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_in_session_ether
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_in_session_given_honesty
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_in_session_by_rules
  [propext, Classical.choice, Quot.sound]

-- Funds at a `take` and at a `transfer`, and the bound (`TakeFunds`).
#expect_axioms Blanc.V4.Headline.v4_take_funds_ether
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_take_funds_given_honesty
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_take_funds_by_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_transfer_funds_given_honesty
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_transfer_funds_by_rules
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.owed_le_of_solvent
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.owed_lt_limit
  [propext, Classical.choice, Quot.sound]
