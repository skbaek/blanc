import Blanc.Composition.Uniswap.V4.Usdc.PackedCount
import AxiomAudit

/-! Axiom checks for the Boolean store test and full-frame V2.2 store counts. -/

#expect_axioms Blanc.Lift.isSStore_iff [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.transferStoreCount [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.transferFromStoreCount [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.payStoreCount [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.burnStoreCount [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.mintStoreCount [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.flagStoreCount [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.permitStoreCount [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.approvalStoreCount [propext, Classical.choice, Quot.sound]
