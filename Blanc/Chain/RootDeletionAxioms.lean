import Blanc.Chain.RootDeletion
import AxiomAudit

/-! # Axiom checks for a root's deletions of an account that never self-destructs in it -/

#expect_axioms Blanc.Chain.PlaceCarry.sstore_not_static
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.op_root_fresh
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.stepRecorded_root_deletions
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.PlaceCarry.root_not_deleting
  [propext, Classical.choice, Quot.sound]
