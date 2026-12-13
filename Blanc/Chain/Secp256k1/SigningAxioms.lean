import Blanc.Chain.Secp256k1.Signing
import AxiomAudit

/-! # Axiom audit for EIP-1559 EOA signature existence -/

#expect_axioms Blanc.Chain.Secp256k1.exists_eip1559_signature_of_key [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.exists_eip1559_signature [propext, Classical.choice, Quot.sound]
