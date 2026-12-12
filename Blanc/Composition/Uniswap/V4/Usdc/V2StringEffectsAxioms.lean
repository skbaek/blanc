import Blanc.Composition.Uniswap.V4.Usdc.V2StringEffects
import AxiomAudit

/-! Storage extent and allowance and balance effects of USDC metadata initializers. -/

#expect_axioms Blanc.Lift.StoresToReturn.storeStackAfter [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SolcStringStore.storesWithHeader [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.BinaryDispatch.callSuffixWith [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.local_word [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.local_word_after_store [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.BalancesWithin.of_nonincrease [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.StringFrame.kinds [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v2Strings [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v21Strings [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.v22Strings [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.Header.exit [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.effect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.Effect.supply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Upgrade.Effect.mapping [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.StringFrame.allowance [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.StringFrame.supply [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.StringFrame.nameLedger [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.StoresToReturn.storeStackNext [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.MoveFlags.maskedStore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.MoveFlags.set [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.MoveFlags.finalWrites [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.Packed.MoveFlags.suffix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Usdc.StringFrame.packedLedger [propext, Classical.choice, Quot.sound]
