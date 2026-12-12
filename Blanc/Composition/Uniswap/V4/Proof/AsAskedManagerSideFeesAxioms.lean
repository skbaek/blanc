import Blanc.Composition.Uniswap.V4.Proof.AsAskedManagerSideFees
import AxiomAudit

/-! # Exact axiom check of the position after the manager's liquidity call -/

#expect_axioms Blanc.V4.Proof.join_holds_of_nonneg
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.liquidity_updated_frame
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.CallView.RanAt.callMade_mem
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.feesAfresh_at_call
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.feesReported_at_call
  [propext, Classical.choice, Quot.sound]

