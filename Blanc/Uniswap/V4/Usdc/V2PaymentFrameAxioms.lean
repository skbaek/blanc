import Blanc.Uniswap.V4.Usdc.V2PaymentFrame
import AxiomAudit

/-! Signed payments through the replay marker and the ordinary transfer helper. -/

#expect_axioms Blanc.Lift.SFunc.RunSpine.pushed_dup [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SFunc.RunSpine.two_inputs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SFunc.RunSpine.three_inputs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SFunc.RunSpine.ret_tail [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Through.run [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Through.of_entry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.return_of_noFinish [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.Search.effects [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.RawTransfer.runWords [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.readWord [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.writeWord [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.transferWords [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Ledger.of_kept [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.Guard.linked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.replay [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v2Pays [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v21Pays [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v22Pays [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.payment [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v2Payment [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v21Payment [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Authorization.v22Payment [propext, Classical.choice, Quot.sound]
