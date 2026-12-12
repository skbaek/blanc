import Blanc.Composition.Uniswap.V4.Proof.MintSparesRequest
import AxiomAudit

/-! # Axiom audit for nothing storing before a mint's store of `nextTokenId` (`Proof/MintSparesRequest.lean`) -/

#expect_axioms Blanc.V4.Proof.MintSparesRequest.not_mem_of_prefix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.endMem [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.storeFree_trans [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.storeFree_of_stores [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.storeFree_suffix [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.storeFree_of_ahead [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.mintC_sendsSafe [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.spareBody [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.mintSpare [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.spareSpecs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.withoutUnlock_spares [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.callback_spares [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.request_mintSpares [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.mintRoundSpecs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.withoutUnlock_rel [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.callback_rel [propext, Classical.choice, Quot.sound]
