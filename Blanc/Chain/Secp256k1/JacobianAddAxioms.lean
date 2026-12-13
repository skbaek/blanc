import Blanc.Chain.Secp256k1.JacobianAdd
import AxiomAudit

/-! # Axiom checks for full Jacobian addition -/

#expect_axioms Blanc.Chain.Secp256k1.FullAdd.zero_left [propext]
#expect_axioms Blanc.Chain.Secp256k1.FullAdd.zero_right [propext]
#expect_axioms Blanc.Chain.Secp256k1.FullAdd.finite
  [propext, Classical.choice, Quot.sound]
