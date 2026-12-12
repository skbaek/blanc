import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureEncoder
import AxiomAudit

/-! Exact dependencies of both branches of the V2.2 signature check. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Signature.contract [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.checked [propext, Classical.choice, Quot.sound]
