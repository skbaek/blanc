import Blanc.Chain.Secp256k1.Primes
import AxiomAudit

/-! # Axiom audit for secp256k1 curve-order primality -/

#expect_axioms Blanc.Chain.Secp256k1.curveOrder_prime [propext, Classical.choice, Quot.sound]
