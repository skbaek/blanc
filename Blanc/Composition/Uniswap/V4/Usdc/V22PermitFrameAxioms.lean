import Blanc.Composition.Uniswap.V4.Usdc.V22PermitFrame
import AxiomAudit

/-! Exact dependencies of V2.2 authorization and the combined allowance result. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Signature.decodeAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.authorized [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetAllowanceOrRescue [propext, Classical.choice, Quot.sound]
