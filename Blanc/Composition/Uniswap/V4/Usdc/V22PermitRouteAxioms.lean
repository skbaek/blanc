import Blanc.Composition.Uniswap.V4.Usdc.V22PermitRoute
import AxiomAudit

/-! Exact dependencies of both V2.2 permit handlers. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Signature.noReturnTable [propext, Classical.choice]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.allocation [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.permit [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.packed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.fixed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.dynamic [propext, Classical.choice, Quot.sound]
