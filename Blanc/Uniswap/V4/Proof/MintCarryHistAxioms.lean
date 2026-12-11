import Blanc.Uniswap.V4.Proof.MintCarryHist
import AxiomAudit

/-! # Exact axiom checks of the mint invariant's history carry (skeleton) -/

#expect_axioms Blanc.V4.Proof.MintInv.of_words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintInv'_respect [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintInv'.of_words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintFrm.descend [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintFrm.halt_posm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintFrm.next_strangerCallback [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mint_nested [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintCarry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintRootRule [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintBlock [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.positionLiquidity_freshAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintInv_base_max [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintInv_history [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintSeen_history [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintInvCarried_of_obligations [propext, Classical.choice, Quot.sound]
