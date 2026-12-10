import Blanc.Uniswap.V4.Proof.IntegrityInterface
import Blanc.Uniswap.V4.Proof.F2Integrity
import AxiomAudit

/-!
# The axioms the integrity interface's theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`), as
`WithdrawalExactAxioms.lean` does for the exactness theorems. A `sorry` anywhere under a proof
shows here as `sorryAx`.

The joining theorem `v4_position_kept_of_pieces` takes the walks' deliverables and the carry's
stated pieces as hypotheses, so its row shows that nothing else stands under it. The two F2
theorems the carry will use at the manager (`positionStoresOwned`, `poolStoresNamed`) are listed
with it: their closure was rebuilt for this unit (D14, row A1).
-/

#expect_axioms Blanc.V4.Proof.v4_position_kept_of_pieces
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmFrameRules_of_rows
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.v4_position_kept_throughout_of_pieces
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmPastRules_of_rows
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmFrameRulesOn_of_shell_handlers
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmFrameRulesOn_rowB2ef
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmFrameRulesOn.stops
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.frameStops_of_finished
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.getElem_mem_drop
  [propext, Quot.sound]
#expect_axioms Blanc.V4.Proof.approvedOrOwner_iff_passes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.CheckedBefore.earlier
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.samePosition_refl
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.keptAt_read
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.positionStoresOwned
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.poolStoresNamed
  [propext, Classical.choice, Quot.sound]
