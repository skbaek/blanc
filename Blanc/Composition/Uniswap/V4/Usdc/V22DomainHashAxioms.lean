import Blanc.Composition.Uniswap.V4.Usdc.V22DomainHash
import AxiomAudit

/-! Exact dependencies of signature preservation during the V2.2 domain hash. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.Saved.keep [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.Saved.keepLeft [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.Saved.keepRight [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.Saved.advance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.Saved.of_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Permit22.hash [propext, Classical.choice, Quot.sound]
