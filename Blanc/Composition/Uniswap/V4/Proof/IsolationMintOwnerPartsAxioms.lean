import Blanc.Composition.Uniswap.V4.Proof.IsolationMintOwnerParts
import AxiomAudit

/-! # Exact axiom checks of the owner word across a mint request's own frame -/

#expect_axioms Blanc.V4.Proof.request_mintStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.OwnerFrm.of_unlocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.ownerRecord_of_unlocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.owner_kept_of_unlocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.prefix_owner_of_unlocked [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.owner_kept_of_mintStores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.tailCarryOn [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.tail_recordOn [propext, Classical.choice, Quot.sound]
