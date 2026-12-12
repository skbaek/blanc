import Blanc.Composition.Uniswap.V4.Usdc.BookCarry
import AxiomAudit

/-! Storage carry at a block with known proxy routing and well-formed checkpoints. -/

#expect_axioms Blanc.V4.Usdc.Books.through_block [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.keeps_noAllowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.through_block_writes [propext, Classical.choice, Quot.sound]
