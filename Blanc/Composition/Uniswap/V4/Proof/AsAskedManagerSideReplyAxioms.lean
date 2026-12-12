import Blanc.Composition.Uniswap.V4.Proof.AsAskedManagerSideReply
import AxiomAudit

/-! # Exact axiom check of the reply's net amounts at the manager's frame -/

#expect_axioms Blanc.V4.Proof.beforeCall_of_hookRunsBefore
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.liquidity_updateSegment_books
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.netOfFees_exact_frame
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.netOfFees_exact_add
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.netOfFees_exact_remove
  [propext, Classical.choice, Quot.sound]

