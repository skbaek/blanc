import Blanc.Composition.Uniswap.V4.Proof.IsolationNextId
import AxiomAudit

/-! # Exact axiom checks of the `nextTokenId` carry below a request -/

#expect_axioms Blanc.V4.Proof.sparesNextId_of_noSStore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmPreApart.left_part [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.not_nextId_of_pair [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.approval_entries_sparesNextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.permit_entries_sparesNextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.transfer_entries_sparesNextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.subscribe_entries_sparesNextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.multicall_sparesNextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.external_views_sparesNextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.permit2_sparesNextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.initializePool_sparesNextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.other_entry_sparesNextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posm_sparesNextId_off_requests [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callback_noSStore_of_notManager [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmOwnApartIn.of_filed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.QuietFrm.sparesNextId [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.nextIdCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.nextId_below [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.RanAt.nextId_kept [propext, Classical.choice, Quot.sound]
