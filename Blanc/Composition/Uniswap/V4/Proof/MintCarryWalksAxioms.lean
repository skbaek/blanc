import Blanc.Composition.Uniswap.V4.Proof.MintCarryWalks
import AxiomAudit

/-! # Exact axiom checks of the mint carry's walks and obligation (e) -/

#expect_axioms Blanc.V4.Proof.posm_ownerStore_nonzero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintFrm.notRequest [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintFirst3_posmNext [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.filedOther_posmNext [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mint_posmNext [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintCarryObligations_of_walks [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.NestedZeroSpacing.mono [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.BurnRemovesAll.mono [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.sload_withPosmWord_self [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.sload_withPosmWord_ne [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.recordRef_info [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.poolKeyPre_recordRef [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.infoSlot_ne_ownerSlot [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.recordRef_owner [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmSlotsApart_of_ref [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.RequestPositionHashedCall.call [propext, Classical.choice, Quot.sound]
