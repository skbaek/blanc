import Blanc.Composition.Uniswap.V4.Usdc.BalanceHistory
import AxiomAudit

/-! Exact dependencies for the BalanceHistory proofs. -/

#expect_axioms Blanc.V4.Usdc.Books.current_iff [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.backed_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.through_balance_block [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.balances_at_creation [propext, Classical.choice, Quot.sound]
