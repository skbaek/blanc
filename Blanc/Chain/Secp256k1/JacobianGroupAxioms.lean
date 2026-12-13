import Blanc.Chain.Secp256k1.JacobianGroup
import AxiomAudit

#expect_axioms Blanc.Chain.Secp256k1.jaune_add_sound
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.jaune_toAffine_coords
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.jaune_toAffine_sound
  [propext, Classical.choice, Quot.sound]
