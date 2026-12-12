import Blanc.Composition.Uniswap.V4.Usdc.QuietFrames
import AxiomAudit

/-! Exact dependencies of the USDC frame conditions for the history induction. -/

#expect_axioms Blanc.V4.Usdc.usdcScope_noStateGas [propext]
#expect_axioms Blanc.V4.Usdc.quiet_of_storeFree [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.quiet_of_library [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetLedger_quiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.mainnetAllowance_quiet [propext, Classical.choice, Quot.sound]
