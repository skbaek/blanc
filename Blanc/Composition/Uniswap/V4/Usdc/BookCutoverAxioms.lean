import Blanc.Composition.Uniswap.V4.Usdc.BookCutover
import AxiomAudit

/-! Exact dependencies for the BookCutover proofs. -/

#expect_axioms Blanc.V4.Usdc.Books.backed_writes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.final_stores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.current_mem [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.book_writes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.current_exit [propext, Classical.choice, Quot.sound]
