import Blanc.Uniswap.V4.Usdc.PackedMint
import Blanc.Uniswap.V4.Usdc.PackedBurn
import AxiomAudit

/-! Exact dependencies of V2.2 mint and burn, including shared handler steps. -/

#expect_axioms Blanc.V4.Usdc.RawBurnFrame.stop [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawMint.quotaStore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.mintHandler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.mint [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Mint.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.Mint.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.burnHandler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.burn [propext, Classical.choice, Quot.sound]
