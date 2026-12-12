import Blanc.Composition.Uniswap.V4.Usdc.BookStorage
import AxiomAudit

/-! Storage projections and the bridge from the seed to the target statements. -/

#expect_axioms Blanc.V4.Usdc.Books.noAllowance_keys [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.covered_keys [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.covered_iff [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.seed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.packed_of_raw [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.headline [propext, Classical.choice, Quot.sound]
