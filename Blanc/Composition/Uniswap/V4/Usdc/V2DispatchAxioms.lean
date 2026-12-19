import Blanc.Composition.Uniswap.V4.Usdc.V2Dispatch
import AxiomAudit

/-! Exact dependencies of the binary dispatcher and three USDC instantiations. -/

#expect_axioms Blanc.Lift.BinaryDispatch.Covered.enter [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.dispatch [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.Search.run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.Search.toHandler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.Search.quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Routes.enter [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Routes.passive [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2Routes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21Routes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Routes [propext, Classical.choice, Quot.sound]
