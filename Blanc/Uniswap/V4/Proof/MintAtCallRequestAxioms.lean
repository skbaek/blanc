import Blanc.Uniswap.V4.Proof.MintAtCallRequest
import AxiomAudit

/-! # Axiom audit for a mint at its liquidity call (`Proof/MintAtCallRequest.lean`) -/

#expect_axioms Blanc.V4.Proof.MintAtCallRequest.nextPositionNumber_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.MintAtCallRequest.mintAtCallBase [propext, Classical.choice, Quot.sound]
