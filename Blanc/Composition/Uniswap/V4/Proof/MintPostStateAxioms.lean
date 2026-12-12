import Blanc.Composition.Uniswap.V4.Proof.MintPostState
import AxiomAudit

/-! # Axiom audit for the mint's post-state at its liquidity call -/

#expect_axioms Blanc.V4.Proof.MintSparesRequest.mintRoundSpecsFor [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.withoutUnlock_relFor [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintSparesRequest.callback_relFor [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintPostWrites.readMintWrites [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintPostWalk.request_mintValues [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintAtCallPosition [propext, Classical.choice, Quot.sound]
