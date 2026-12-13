import Blanc.Chain.Secp256k1.Jacobian
import AxiomAudit

/-! # Axiom audit for secp256k1 field primality, Jacobian ops, and generator order -/

#expect_axioms Blanc.Chain.Secp256k1.prime_prime [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.jaune_double_sound [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.jaune_mixedAdd_sound [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.jaune_mulLoop_sound [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.generator_order_eq [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.generator_addOrderOf [propext, Classical.choice, Quot.sound]
