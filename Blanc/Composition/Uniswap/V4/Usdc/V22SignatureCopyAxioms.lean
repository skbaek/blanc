import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureCopy
import AxiomAudit

/-! Exact dependencies of the V2.2 ERC-1271 reply and recorded call. -/

#expect_axioms Blanc.Lift.Memory.wordAt_write_sliceD [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.Safe.of_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.reply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.afterStatic [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.staticResult [propext, Classical.choice, Quot.sound]
