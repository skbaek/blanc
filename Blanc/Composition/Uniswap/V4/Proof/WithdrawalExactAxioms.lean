import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExactRun
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExactSlots
import AxiomAudit

/-!
# The axioms the withdrawal's exactness theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly `propext`,
`Classical.choice` and `Quot.sound`, by the pinned Jaune's from-scratch walk (`#expect_axioms`,
module `AxiomAudit`), as `HeadlineAxioms.lean` does for the proved statements. A `sorry` anywhere
under a proof shows here as `sorryAx`.
-/

#expect_axioms Blanc.V4.Lp.modifyWords
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ModifyWords.sget_cleared
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ModifyWords.growth_congr
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ModifyWords.price
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ModifyWords.feeReads_at
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ModifyWords.feeReads_ticks
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.FeeReads.fits
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.FeeReads.word
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.FeeReads.snapshot
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.toNat_mod_of_toInt_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.NegativeModifyCore.exact
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_negative_runExact
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.ZeroModifyContinuation.exact
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.withdrawalUntil_zero_runExact
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.positionWords_apart
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.wordsApart_of_preApart
  [propext, Classical.choice, Quot.sound]
