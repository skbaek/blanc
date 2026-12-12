import Blanc.Composition.Uniswap.V4.Proof.FeesOwedSnapshotJoin
import AxiomAudit

/-!
# The axioms the snapshot join of the fee chain reaches

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed:
`propext`, `Classical.choice` and `Quot.sound`, or fewer of them. The check is the pinned Jaune's
from-scratch walk (`#expect_axioms`, module `AxiomAudit`), as `FeesOwedBridgesAxioms.lean` does for
the call-view bridges. A `sorry` anywhere under a proof shows here as `sorryAx`.
-/

-- Where the manager took the snapshot, on the frame's spine (`FeesOwedSnapshotJoin`).
#expect_axioms Blanc.V4.Headline.liquidityCall_only_before
  [propext, Classical.choice, Quot.sound]
-- The concrete Item and CallMade types already depend on Classical.choice.
#expect_axioms Blanc.V4.Headline.lastCall?_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.snapshotWorld_sload_updated
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.snapshotWorld_growth_updated
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.seeded_resumeStep
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.positionLast_after_updated_of
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.updated_books_quiet
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.positionLast_after_updated
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.positionLast_after_eq_snapshotGrowth
  [propext, Classical.choice, Quot.sound]

-- F7's walk fact (a1), exported (`F7SkipCore`, `F7BeforeHook`, `F7Assembly`).
#expect_axioms Blanc.V4.Proof.afterLast_ofJoin
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.afterLast_skipBefore
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.beforeHook_join
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.f7Core_beforeHook
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.afterLast_beforeHook
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.liquidity_afterLast
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.f7_afterLast
  [propext, Classical.choice, Quot.sound]

-- The two walk facts at the snapshot join, proved (`FeesOwedSnapshotJoin`).
#expect_axioms Blanc.V4.Headline.liquidity_afterLast_of_updated
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.callRan_afterWords
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.positionLast_after_eq_snapshotGrowth_ofWalk
  [propext, Classical.choice, Quot.sound]
