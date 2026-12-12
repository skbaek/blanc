import Blanc.Composition.Uniswap.V4.Usdc.StoreKinds
import AxiomAudit

/-! Axiom checks for the two pointwise storage obligations. -/

#expect_axioms Blanc.V4.Usdc.UsdcStoreKind.keeps [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.UsdcStoresClassified.proxy [propext, Classical.choice, Quot.sound]
