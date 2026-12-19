import Blanc.Composition.Uniswap.V4.Usdc.PackedFlagFrame
import AxiomAudit

/-! Exact dependencies of V2.2 blacklist effects. -/

#expect_axioms Blanc.V4.Usdc.Packed.Flag.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Flag.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.highBit [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.setFlag [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.runUpdate [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.committed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.blacklist [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.unBlacklist [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.setFlagResult [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.updateResult [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.runResult [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.Result.effect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.checkedResult [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.blacklistResult [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.unBlacklistResult [propext, Classical.choice, Quot.sound]
