import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureCall
import AxiomAudit

/-! Exact dependencies of the permit signature packet through the reply checks. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Signature.sendCheck [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.copyCheck [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.encodeCheck [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Usdc.Authorization.Signature.payCopyCheck [propext, Classical.choice, Quot.sound]
