import Blanc.Uniswap.V4.Proof.F3PostingIdentity
import AxiomAudit

/-! # Identity of changed account deltas -/

#expect_axioms Blanc.V4.Proof.Postings.point [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.Postings.changed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.LiquidityPosted.point [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ClearWorldEffect.point [propext, Classical.choice, Quot.sound]
