import Blanc.Composition.Uniswap.V4.Usdc.V22SignatureResult
import AxiomAudit

/-! Exact dependencies of the signature library return and its caller continuation. -/

#expect_axioms Blanc.Lift.BinaryDispatch.LocatedClaim.resume [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.LocatedClaim.returned [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.result [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Signature.invoke [propext, Classical.choice, Quot.sound]
