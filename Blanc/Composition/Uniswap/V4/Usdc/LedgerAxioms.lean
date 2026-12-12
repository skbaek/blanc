import Blanc.Composition.Uniswap.V4.Proof.UsdcCutover
import Blanc.Composition.Uniswap.V4.Proof.TokenBalanceCoverage
import AxiomAudit

/-! # Exact axiom audit of the USDC balance coverage lemmas -/

#expect_axioms Blanc.V4.Proof.usdc_cutover [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.BalancesWithin.of_changed [propext, Classical.choice, Quot.sound]
