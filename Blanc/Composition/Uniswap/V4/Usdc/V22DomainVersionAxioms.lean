import Blanc.Composition.Uniswap.V4.Usdc.V22DomainVersion
import AxiomAudit

/-! Exact dependencies of the V2.2 domain version and chain ID continuations. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.clean [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.versionCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.versionJump [propext, Classical.choice, Quot.sound]
