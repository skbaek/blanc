import Blanc.Composition.Uniswap.V4.Exec.AcceptanceUsdc
import AxiomAudit

/-! Transaction 115 USDC readings and conduct at the recorded withdrawal. -/

#expect_axioms Blanc.V4.Witness.Acceptance.UsdcReadings.read [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.UsdcEntries.roles [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.UsdcReadings.silent [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Witness.Acceptance.UsdcReadings.conduct [propext, Classical.choice, Quot.sound]
