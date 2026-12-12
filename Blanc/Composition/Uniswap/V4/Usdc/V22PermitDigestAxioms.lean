import Blanc.Composition.Uniswap.V4.Usdc.V22PermitDigest
import AxiomAudit

/-! Exact dependencies of the V2.2 permit digest and nonce handling. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.withNonce [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.withDomain [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.digest [propext, Classical.choice, Quot.sound]
