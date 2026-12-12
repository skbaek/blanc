import Blanc.Composition.Uniswap.V4.Usdc.V2PermitFrame
import AxiomAudit

/-! Exact dependencies of successful permit entry paths. -/

#expect_axioms Blanc.Lift.BinaryDispatch.LocatedClaim.committed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.LocatedClaim.call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.passes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.permitV2 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Grant.permitV21 [propext, Classical.choice, Quot.sound]
