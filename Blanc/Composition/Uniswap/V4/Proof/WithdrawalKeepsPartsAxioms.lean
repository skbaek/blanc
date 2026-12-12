import Blanc.Chain.CallFreeKeeps
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRemovalKeeps
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTicksLive
import AxiomAudit

/-! # Exact axiom audit for T3 parts 2 and 4: the removal keeps the record, the ticks stay live -/

#expect_axioms Blanc.Chain.callFree_frame_keeps_account
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.settled_frame_keeps_account
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.withdrawalCallback_removalKeeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.protected_callbackWorld
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.ticksLive_of_tokenState
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.Lp.ticksLive_of_relOn
  [propext, Classical.choice, Quot.sound]
