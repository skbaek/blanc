import Blanc.Uniswap.V4.Proof.LiquidityCallData
import AxiomAudit

/-! # Axiom audit for the liquidity call's data at the request level (`Proof/LiquidityCallData.lean`) -/

#expect_axioms Blanc.V4.Proof.LiquidityCallData.posmCall_congr [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.toNat_add_of_lt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.sliceD_split [propext, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.word_at [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.and_low [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.hook_of_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.incDec_of_params [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.signextend_intW [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.toU256_intWord [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.toU256_wordOf [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.mint_join [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.liqC_of_noMod [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.liqC_sendsSafe [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.increaseSpecL [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.decreaseSpecL [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.mintSpecL [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.liqSpecs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.withoutUnlock_liq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.callback_liq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.request_liqCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.request_noStore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.request_removeCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.request_increaseCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityCallData.request_mintCall [propext, Classical.choice, Quot.sound]
