import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureLibrary
import AxiomAudit

/-! Exact dependencies of signature library authorization from frame entry. -/

#expect_axioms Blanc.Lift.SolcStringDecode.boundedLength [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.library [propext, Classical.choice, Quot.sound]
