import Blanc.Composition.Uniswap.V4.Usdc.PackedMigration
import AxiomAudit

/-! Exact dependencies for both initializeV2_1 handlers and their shared storage lemmas. -/

#expect_axioms Blanc.V4.Usdc.BoolFrame.addressOnly [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.ledgerOfOther [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.plainLedger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mappingLedger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Migration.Coverage.version [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Migration.rawHandler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Migration.v21 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Migration.packedHandler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Migration.v22 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BoolFrame.addressDecoded [propext, Classical.choice, Quot.sound]
