import Blanc.Composition.Uniswap.V4.Usdc.MainnetAllowance
import AxiomAudit

/-! Mainnet allowance from joint USDC upgrade windows. -/

#expect_axioms Blanc.V4.Usdc.Books.mainnet_admin_miss [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.mainnet_window_facts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.noAllowance_mainnet [propext, Classical.choice, Quot.sound]
