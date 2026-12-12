import Blanc.Composition.Uniswap.V4.Usdc.AllowanceOpenings
import AxiomAudit

/-! USDC window and allowance facts from signed openings. -/

#expect_axioms Blanc.V4.Usdc.Books.windows_from_readings [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.noAllowance_from_openings [propext, Classical.choice, Quot.sound]
