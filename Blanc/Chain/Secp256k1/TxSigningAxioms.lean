import Blanc.Chain.Secp256k1.TxSigning
import AxiomAudit

#expect_axioms Blanc.Chain.Secp256k1.sigBytes_decode
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.sigBytes_canonical
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.eip1559_signingHash_eq
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.signedTx_rlp
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.Secp256k1.recoverSender_signedTx
  [propext, Classical.choice, Quot.sound]
