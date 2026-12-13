import Blanc.Chain.Secp256k1.Recover
import AxiomAudit

/-! # Axiom audit for secp256k1.recover soundness and ECDSA signature existence -/

#expect_axioms Blanc.Chain.Secp256k1.secp256k1_recover_of_witness [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.exists_ecdsa_signature [propext, Classical.choice, Quot.sound]
