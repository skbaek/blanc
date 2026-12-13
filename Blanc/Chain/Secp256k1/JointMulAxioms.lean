import Blanc.Chain.Secp256k1.JointMul
import AxiomAudit

#expect_axioms Blanc.Chain.Secp256k1.jaune_jointMul_sound
  [propext, Classical.choice, Quot.sound]
