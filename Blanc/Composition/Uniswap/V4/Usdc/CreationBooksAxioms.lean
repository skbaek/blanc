import Blanc.Composition.Uniswap.V4.Usdc.CreationBooks
import AxiomAudit

/-! Exact dependencies for the CreationBooks proofs. -/

#expect_axioms Blanc.V4.Usdc.Books.no_recovery_on_frames [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.usdcFromCreation_of_reads [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.on_manager_history [propext, Classical.choice, Quot.sound]
