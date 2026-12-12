import Blanc.Composition.Uniswap.V4.Usdc.V1TransferFrame
import AxiomAudit

/-! Exact axiom checks for the deployed V1 transfer and its storage effects. -/

#expect_axioms Blanc.V4.Usdc.V1BalanceStore.keeps_allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1BalanceStore.keeps_wiring [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1TransferEffect.preserves [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Transfer_body [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Transfer_effect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Transfer_frame [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Transfer_allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Transfer_wiring [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Transfer_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v1Transfer_stores [propext, Classical.choice, Quot.sound]
