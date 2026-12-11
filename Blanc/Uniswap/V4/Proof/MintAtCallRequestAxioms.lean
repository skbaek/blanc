import Blanc.Uniswap.V4.Proof.MintAtCallRequest
import AxiomAudit

/-! # Axiom audit for a mint at its liquidity call (`Proof/MintAtCallRequest.lean`) -/

#expect_axioms Blanc.V4.Proof.MintAtCallRequest.nextPositionNumber_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.mintAtCallBase [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.quietC_sendsSafe [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.quietBody [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.quiet_of_next [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.mintQuiet [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.quietSpecs [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.request_quietFromCall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.mint_noStoreFromCall [propext, Classical.choice, Quot.sound]
