import Blanc.Composition.Uniswap.V4.Proof.IntegrityUnlockEntry
import AxiomAudit

/-!
# The axioms F1's entry part reaches

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). A `sorry`
anywhere under a proof shows here as `sorryAx`.
-/

#expect_axioms Blanc.V4.Proof.posmUnlockEntry_of_rows
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.UnlockEntry.rowB2d_sendsNoUnlock
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmUnlockEntry
  [propext, Classical.choice, Quot.sound]
