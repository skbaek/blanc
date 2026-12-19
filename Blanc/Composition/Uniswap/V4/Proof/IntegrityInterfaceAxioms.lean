import Blanc.Composition.Uniswap.V4.Proof.IntegrityInterface
import Blanc.Uniswap.V4.Proof.F2Integrity
import AxiomAudit

/-!
# The axioms the integrity interface's theorems reach

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`), as
`WithdrawalExactAxioms.lean` does for the exactness theorems. A `sorry` anywhere under a proof
shows here as `sorryAx`.

The joining theorems are in `Proof/IntegrityHeadline.lean`, audited by
`IntegrityHeadlineAxioms.lean`. The two F2 theorems the carry uses at the manager
(`positionStoresOwned`, `poolStoresNamed`) are listed here: their closure was rebuilt for this unit
(D14, row A1).
-/

#expect_axioms Blanc.V4.Proof.posmFrameRules_of_rows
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
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.approvedOrOwner_iff_passes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.isOperator_iff_slot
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
