import Blanc.Composition.Uniswap.V4.Usdc.ManagerGrant
import AxiomAudit

/-! USDC validation queries and callers before manager deployment. -/

#expect_axioms Blanc.V4.Usdc.Books.not_approved_of_noStateGas [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.not_approved [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Books.noGrant_before [propext, Classical.choice, Quot.sound]
