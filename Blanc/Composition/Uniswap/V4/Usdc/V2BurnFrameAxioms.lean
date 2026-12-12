import Blanc.Composition.Uniswap.V4.Usdc.V2BurnFrame
import AxiomAudit

/-! Dependencies of the committed V2 and V2.1 burn proofs. -/

#expect_axioms Blanc.Lift.LocatedReturn.logTopics [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawBurn.run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawBurn.v2Failures [propext]
#expect_axioms Blanc.V4.Usdc.RawBurn.v21Failures [propext]
#expect_axioms Blanc.V4.Usdc.RawBurnFrame.burn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawBurnFrame.v2Burn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawBurnFrame.v21Burn [propext, Classical.choice, Quot.sound]
