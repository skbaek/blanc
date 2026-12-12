import Blanc.Composition.Uniswap.V4.Usdc.V2AuthorizationStores
import AxiomAudit

/-! Exact dependencies of the signed handler and store-key restrictions. -/

#expect_axioms Blanc.Lift.BinaryDispatch.Search.handlerOps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v2Cancel [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v2Pay [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v2Grant [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v21Cancel [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v21Pay [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v21Grant [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v22Cancel [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v22Pay [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v22Grant [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.path [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Path.supply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Path.balance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Path.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Guard.paths [propext, Classical.choice, Quot.sound]
