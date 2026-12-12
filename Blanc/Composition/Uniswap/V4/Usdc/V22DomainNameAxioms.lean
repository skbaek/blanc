import Blanc.Composition.Uniswap.V4.Usdc.V22DomainName
import AxiomAudit

/-! Exact dependencies of V2.2 domain construction for any stored token name. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.Saved.scratch [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.domain [propext, Classical.choice, Quot.sound]
