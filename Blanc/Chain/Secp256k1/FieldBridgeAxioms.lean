import Blanc.Chain.Secp256k1.FieldBridge
import AxiomAudit

/-! # Axiom checks for the field and square root bridge -/

#expect_axioms Blanc.Chain.Secp256k1.eq_of_toZMod_eq
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.ofNat_lt
  []

#expect_axioms Blanc.Chain.Secp256k1.add_lt
  []

#expect_axioms Blanc.Chain.Secp256k1.sub_lt
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.mul_lt
  []

#expect_axioms Blanc.Chain.Secp256k1.neg_lt
  []

#expect_axioms Blanc.Chain.Secp256k1.pow_lt
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.inv_lt
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.toZMod_ofNat
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.toZMod_add
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.toZMod_sub
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.toZMod_mul
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.toZMod_neg
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.toZMod_pow
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.toZMod_inv
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.sqrt_of_square
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.sqrt_spec
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.selectRoot_self
  []

#expect_axioms Blanc.Chain.Secp256k1.selectRoot_neg
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.sqrt_selectRoot
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.Secp256k1.sqrt_selectRoot_zero
  [propext, Classical.choice, Quot.sound]
