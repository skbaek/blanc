import Blanc.Composition.Uniswap.V4.Proof.LiquidityCallRequest
import Blanc.Composition.Uniswap.V4.Proof.LiquidityCallBytes
import AxiomAudit

/-! # Axiom audit for the at-most-one liquidity call (`Proof/LiquidityCallRequest.lean`) -/

#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.last_of_noMod [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.noMod_of_head [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.noMod_sendsSafe [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.last_sendsSafe [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.noMod_d8 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.bodySpec2_conv [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.increaseSpec2 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.decreaseSpec2 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.mintSpec2 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.roundC_of_noMod [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.roundC_succ [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.roundC_zero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.roundC_self [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.roundC_self_succ [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.roundC_sendsSafe [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.round_low [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.roundSpecs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.withoutUnlock_last [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.callback_last [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.eq_of_last [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallRequest.request_modifyOnce [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.keyWords_idPre [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.posmCall_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.posmCall_add [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.posmCall_remove [propext, Classical.choice, Quot.sound]
