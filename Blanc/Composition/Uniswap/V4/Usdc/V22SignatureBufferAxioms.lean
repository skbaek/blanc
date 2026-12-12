import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureBuffer
import AxiomAudit

/-! Exact dependencies of the signature buffer walk. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Signature.decode [propext, Classical.choice, Quot.sound]
