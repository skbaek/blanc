import Blanc.Composition.Uniswap.V4.Usdc.V2SpendFrame
import AxiomAudit

/-! Exact dependencies of the V2 and V2.1 transferFrom calls. -/

#expect_axioms Blanc.V4.Usdc.sload_allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1SpendEffect.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.V1SpendEffect.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BoolFrame.decode [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BoolFrame.three [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawSpend.run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawSpend.v2Effect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawSpend.v21Effect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawSpendFrame.handler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawSpendFrame.v2Spend [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawSpendFrame.v21Spend [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawSpendFrame.Effect.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawSpendFrame.Effect.allowance [propext, Classical.choice, Quot.sound]
