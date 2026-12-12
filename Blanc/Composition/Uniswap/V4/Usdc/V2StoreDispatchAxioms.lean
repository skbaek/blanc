import Blanc.Composition.Uniswap.V4.Usdc.V2StoreDispatch
import AxiomAudit

/-! Exact dependencies for the single and nested mapping checks and the selector split. -/

#expect_axioms Blanc.V4.Usdc.frameMapping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2Single [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2Nested [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21Single [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21Nested [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Single [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Nested [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.NestedWrites.kinds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.SingleFrame.kinds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.SingleFrame.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V2Handler.kinds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2Handler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21Handler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Handler_of_flag [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Handler [propext, Classical.choice, Quot.sound]
