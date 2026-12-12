import Blanc.Composition.Uniswap.V4.Usdc.MainnetAssembly
import AxiomAudit

/-! Mainnet window assembly. -/

#expect_axioms Blanc.V4.Usdc.mainnetAssemblyInputs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetImplTrack [propext, Classical.choice, Quot.sound]
