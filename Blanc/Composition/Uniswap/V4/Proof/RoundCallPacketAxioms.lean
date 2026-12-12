import Blanc.Composition.Uniswap.V4.Proof.RoundCallPacket
import AxiomAudit

/-! Axiom audit for the liquidity round's manager call packet. -/

#expect_axioms Blanc.V4.Proof.RoundCallsRequest.modify295Ends [propext, Classical.choice, Quot.sound]
