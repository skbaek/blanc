import Blanc.Composition.Uniswap.V4.Usdc.V2TransferFrame
import AxiomAudit

/-! Exact dependencies of committed transfer calls and their frame effects. -/

#expect_axioms Blanc.Lift.FinishAhead.returnWorld [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.FinishAhead.committed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.LocatedFinish.call [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BoolFrame.finish [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BoolFrame.two [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawTransferFrame.handler [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawTransferFrame.Effect.ledger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawTransferFrame.Effect.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawTransferFrame.v2Transfer [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawTransferFrame.v21Transfer [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.BoolFrame.twoDecoded [propext, Classical.choice, Quot.sound]
