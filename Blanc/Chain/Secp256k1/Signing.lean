import Blanc.Chain.Secp256k1.Recover
import Blanc.Chain.Secp256k1.TxSigning

/-!
# Contract-Agnostic EIP-1559 EOA Signing Existence

Combines `Recover.exists_ecdsa_signature` (two-nonce low-`s` ECDSA signature
existence over `Jaune.secp256k1.recover`) with `TxSigning.recoverSender_signedTx`
(EIP-1559 digest independence and RLP canonical byte encoding) to prove that any
EOA (`IsEoa addr`) can sign any EIP-1559 transaction under any chain id so that
`Jaune.recoverSender` recovers `addr`.
-/

namespace Blanc.Chain.Secp256k1

open Jaune

/-- Given a valid secret scalar `0 < sk < secp256k1.curveOrder`, any chain id,
and any fee-market (EIP-1559) transaction template `tx`, there exist `(v, r, s)`
with canonical low-`s` bounds such that `Jaune.recoverSender` recovers
`addressOf sk` from `signedTx tx v r s`. -/
theorem exists_eip1559_signature_of_key (chain : UInt64)
    {tx : Transaction} {id : UInt64} {tip cap : Nat}
    {dest : Option Address} {access : AccessList}
    (ht : tx.type = .eip1559 id tip cap dest access)
    {sk : Nat} (hsk0 : 0 < sk) (hskn : sk < secp256k1.curveOrder) :
    ∃ (v : Bool) (r s : U256),
      0 < r.toNat ∧ r.toNat < secp256k1.curveOrder ∧
      0 < s.toNat ∧ s.toNat ≤ secp256k1.curveOrder / 2 ∧
      recoverSender chain (signedTx tx v r s) = .ok (addressOf sk) := by
  rcases exists_ecdsa_signature hsk0 hskn (eip1559SigningHash tx) with
    ⟨v, r, s, hr0, hrn, hs0, hsn, hrec⟩
  exact ⟨v, r, s, hr0, hrn, hs0, hsn,
    recoverSender_signedTx chain ht ⟨hr0, hrn⟩ ⟨hs0, hsn⟩ hrec⟩

/-- Any EOA (`IsEoa addr`) can sign any fee-market (EIP-1559) transaction
template under any chain id so that `Jaune.recoverSender` recovers `addr`. -/
theorem exists_eip1559_signature (chain : UInt64)
    {tx : Transaction} {id : UInt64} {tip cap : Nat}
    {dest : Option Address} {access : AccessList}
    (ht : tx.type = .eip1559 id tip cap dest access)
    {addr : Address} (heoa : IsEoa addr) :
    ∃ (v : Bool) (r s : U256),
      recoverSender chain (signedTx tx v r s) = .ok addr := by
  rcases heoa with ⟨sk, hsk0, hskn, rfl⟩
  rcases exists_eip1559_signature_of_key chain ht hsk0 hskn with ⟨v, r, s, _, _, _, _, hok⟩
  exact ⟨v, r, s, hok⟩

end Blanc.Chain.Secp256k1
