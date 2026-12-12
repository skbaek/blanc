import Blanc.Composition.Uniswap.V4.Usdc.V1TransferLedger
import AxiomAudit

/-! # Exact axioms of the V1 transfer accounting lemmas -/

#expect_axioms Blanc.V4.Usdc.V1BalanceStore.of_sstore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1BalanceSlot_apart [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Transfer_preserves_balances [propext, Classical.choice, Quot.sound]
