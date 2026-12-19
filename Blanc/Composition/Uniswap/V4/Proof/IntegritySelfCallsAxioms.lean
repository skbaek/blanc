import Blanc.Composition.Uniswap.V4.Proof.IntegritySelfCalls
import AxiomAudit

/-! # Exact axiom audit for F2 (H-self): the position manager calls itself only outside the rows -/

#expect_axioms Blanc.V4.Proof.selector_not_row_of_head
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.outsideSpecs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.request_spawns_outside
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.other_spawns_outside
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmCallsSelfOutsideRows
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.approval_entries_no_spawn
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.permit_entries_spawns
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.transfer_entries_spawns
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.subscribe_entries_spawns
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modify_spawn_head
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.view_quiet
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.fallback_quiet
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestWalk
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.dispatchPartition
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.rowSelectors_eq
  [propext, Classical.choice, Quot.sound]
