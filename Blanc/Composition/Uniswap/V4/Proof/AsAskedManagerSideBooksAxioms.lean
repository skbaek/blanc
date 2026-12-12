import Blanc.Composition.Uniswap.V4.Proof.AsAskedManagerSideBooks
import AxiomAudit

/-! # Exact axiom check of the manager's books where every call starts -/

#expect_axioms Blanc.V4.Headline.poolBooks_nonManagerSpine'
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.seededFrame_spineBooks
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.booksCarry
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.seededFrame_callBooks
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.relOn_at_call_of_block
  [propext, Classical.choice, Quot.sound]

