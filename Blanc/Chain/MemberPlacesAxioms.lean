import Blanc.Chain.MemberPlaces
import AxiomAudit

/-! # Exact axiom audit for a delegation-closed set's code at every place -/

#expect_axioms Blanc.Chain.codeAtPoints_append
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.codeAtPoints_cons
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.rootPoints_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.topPoints_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.txSettlementPoints_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.opPoints_code
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.opPoints_visit
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.stepRecorded_opAfter
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.opPoints_member
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.body_member_points
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.blockRun_member_points
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.memberPoint_tip
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_member_places
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_member_places_after
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.tipPoint_quiet
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.History.tip_place
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.history_member_places_from_tip
  [propext, Classical.choice, Quot.sound]
