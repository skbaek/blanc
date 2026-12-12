import Blanc.Composition.Uniswap.V4.Proof.MintWindowInv
import AxiomAudit

/-! # Exact axiom checks of the mint window's invariant -/

#expect_axioms Blanc.V4.Proof.posmLiquidityOwned_base [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidity_zero_of_unowned [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmLiquidityOwned_respect [propext, Classical.choice, Quot.sound]
