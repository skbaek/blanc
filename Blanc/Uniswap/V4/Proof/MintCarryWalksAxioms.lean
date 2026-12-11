import Blanc.Uniswap.V4.Proof.MintCarryWalks
import AxiomAudit

/-! # Exact axiom checks of the mint carry's walks and obligation (e) -/

#expect_axioms Blanc.V4.Proof.posm_ownerStore_nonzero [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintFrm.notRequest [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mint_posmNext [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintCarryObligations_of_walks [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.NestedZeroSpacing.mono [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.BurnRemovesAll.mono [propext, Classical.choice, Quot.sound]
