import Blanc.Composition.Uniswap.V4.Usdc.V22SignaturePacket
import AxiomAudit

/-! Exact dependencies of the signature packet copy and call. -/

#expect_axioms Blanc.V4.Usdc.Authorization.Signature.packetCall [propext, Classical.choice, Quot.sound]
