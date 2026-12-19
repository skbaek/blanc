import Blanc.Chain.Secp256k1.JacobianAffine
import AxiomAudit

/-! # Axiom checks for Jaune's affine conversion of full sums -/

#expect_axioms Blanc.Chain.Secp256k1.FullAdd.affine_zero
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.FullAdd.reads_ofAffine
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.FullAdd.Reads.affine
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.FullAdd.reads_div
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.FullAdd.affine_add
  [propext, Classical.choice, Quot.sound]
