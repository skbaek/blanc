import Blanc.Uniswap.V4.Proof.SolvencyEtherProof
import Blanc.Uniswap.V4.Proof.SolvencyTokenProof
import Blanc.Uniswap.V4.Proof.SolvencyByRulesCallProof
import Blanc.Uniswap.V4.Proof.FeesOwedProof
import Blanc.Uniswap.V4.Proof.FeeAccrualCallBooks
import Blanc.Uniswap.V4.Proof.FeeAccrualProof
import AxiomAudit

/-!
# The axioms the proved Uniswap v4 statements reach

Each row fails this file's elaboration unless the named proof reaches exactly `propext`,
`Classical.choice` and `Quot.sound`. The walk is the pinned Jaune's from-scratch one
(`#expect_axioms`, module `AxiomAudit`), the same walker `scripts/AxiomCheck.lean` runs over the
whole library; Lean's own axiom report is not the verdict source. A `sorry` anywhere under a
proof shows here as `sorryAx`.

The proof modules are not yet registered in `Blanc.lean`, so the library-wide walk does not reach
them. These rows hold the six proofs until it does.
-/

#expect_axioms Blanc.V4.Headline.v4_solvent_ether_headline_native
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_given_honesty_native
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_solvent_by_rules_headline_native
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_fees_owed_headline_native
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_fee_growth_accrues_native
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.v4_fees_accrue_by_range_native
  [propext, Classical.choice, Quot.sound]
