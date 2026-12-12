import Blanc.Composition.Uniswap.V4.Usdc.BookDispatch
import AxiomAudit

/-! Exact dependencies for the BookDispatch proofs. -/

#expect_axioms Blanc.V4.Usdc.Books.routed_child [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.routed_visits [propext, Classical.choice, Quot.sound]
