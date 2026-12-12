import Blanc.Composition.Uniswap.V4.Proof.MintBase
import AxiomAudit

/-! # Exact axiom checks of the mint's base case -/

#expect_axioms Blanc.V4.Proof.replayed_zero_of_undisturbed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.replayed_base_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unmintedEmptyFrom_of [propext, Classical.choice, Quot.sound]
