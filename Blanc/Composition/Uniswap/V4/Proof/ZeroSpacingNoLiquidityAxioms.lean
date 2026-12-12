import Blanc.Composition.Uniswap.V4.Proof.ZeroSpacingNoLiquidity
import AxiomAudit

/-! # Exact axiom checks of no liquidity under a pool of tick spacing zero -/

#expect_axioms Blanc.V4.Proof.relOn_zeroSpacing_uninit [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.relOn_zeroSpacing_words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.NoLiquidityAtZeroSpacing.mono [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.noLiquidityAtZeroSpacing_of_fresh [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.noLiquidityAtZeroSpacing [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.noLiquidityAtZeroSpacing_roots [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.noLiquidityAtZeroSpacing_position [propext, Classical.choice, Quot.sound]
