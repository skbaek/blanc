import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureTest
import AxiomAudit

/-! Exact dependencies of the V2.2 reply tests. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Signature.tested [propext, Classical.choice, Quot.sound]
