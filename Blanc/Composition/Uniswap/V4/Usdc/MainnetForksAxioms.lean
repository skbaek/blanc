import Blanc.Composition.Uniswap.V4.Usdc.MainnetForks
import AxiomAudit

/-! Mainnet fork scope from a single timestamp bound. -/

#expect_axioms Blanc.V4.Usdc.mainnetForksInRange [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetImplTrack_of_creation [propext, Classical.choice, Quot.sound]
