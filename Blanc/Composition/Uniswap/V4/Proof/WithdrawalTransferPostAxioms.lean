import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTransferPost
import AxiomAudit

/-!
# The axioms the transfer post-world theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly `propext`,
`Classical.choice` and `Quot.sound`, by the pinned Jaune's from-scratch walk (`#expect_axioms`,
module `AxiomAudit`), as `WithdrawalExactAxioms.lean` does for the exactness theorems. A `sorry`
anywhere under a proof shows here as `sorryAx`.
-/

#expect_axioms Blanc.Chain.run_endKept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.call_keeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.callDone_keeps
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takeTransferReturn_kept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.call_keeps_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.callDone_keeps_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takeTransferReturn_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takeTransfer_of_frames
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takePairStage_posted
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.takePairStage_of_kept
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.take0_post
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.take1_post
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.TakeTransfersAvoid.posts
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.unnotifiedTakePairTail_of_avoids
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Lp.notifiedTakePairTail_of_avoids
  [propext, Classical.choice, Quot.sound]
