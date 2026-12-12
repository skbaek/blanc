import Blanc.Composition.Uniswap.V4.Usdc.BookHistory
import AxiomAudit

/-! USDC storage across the seven stretches, from the seed through creation. -/

#expect_axioms Blanc.V4.Usdc.Books.through_windows [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.noAllowance_at_creation [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.through_ready [propext, Classical.choice, Quot.sound]
