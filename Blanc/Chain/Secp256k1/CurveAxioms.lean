import Blanc.Chain.Secp256k1.Curve
import AxiomAudit

/-! # Axiom audit for secp256k1 affine group law and cardinality bound -/

#expect_axioms Blanc.Chain.Secp256k1.AffinePt.add_assoc [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.AffinePt.card_le_two_mul_add_one [propext, Classical.choice, Quot.sound]
