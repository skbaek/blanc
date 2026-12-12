import Blanc.Composition.Uniswap.V4.Usdc.ManagerHistory
import AxiomAudit

/-! USDC grant exclusions from account history and the creation block. -/

#expect_axioms Blanc.V4.Usdc.Books.noGrant_from_reads [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.noAllowance_from_reads [propext, Classical.choice, Quot.sound]
