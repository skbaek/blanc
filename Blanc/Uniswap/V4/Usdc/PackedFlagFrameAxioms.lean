import Blanc.Uniswap.V4.Usdc.PackedFlagFrame
import AxiomAudit

/-! Exact dependencies of V2.2 blacklist effects. -/

#expect_axioms Blanc.V4.Usdc.Packed.Flag.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Flag.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.highBit [propext, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.setFlag [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.runUpdate [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.committed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.blacklist [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Blacklist.unBlacklist [propext, Classical.choice, Quot.sound]
