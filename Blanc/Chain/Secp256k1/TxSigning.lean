import Jaune.Execution

/-! # Recovering the sender of a signed fee-market transaction

The signing digest uses the chain identifier in the envelope. The separate
chain argument of Jaune's sender recovery is used only by legacy transactions.
Admission still checks the envelope against the chain. -/

namespace Blanc.Chain.Secp256k1

open Jaune

private theorem trim_spec (bs : Bytes) :
    Bytes.toU256 (trimZero bs) = bs.toU256 ∧ trimZero (trimZero bs) = trimZero bs := by
  induction bs with
  | nil => exact ⟨rfl, rfl⟩
  | cons b bs ih =>
    have head : trimZero (b :: bs) = if b = 0 then trimZero bs else b :: bs := by
      simp only [trimZero, List.dropWhile_cons, decide_eq_true_eq]
    by_cases e : b = 0
    · subst b
      rw [head, ite_eq_left rfl, Bytes.toU256_zero_cons]
      exact ih
    · rw [head, ite_eq_right e]
      exact ⟨rfl, head.trans (ite_eq_right e)⟩

/-- The same minimal big-endian word used for each RLP signature scalar. -/
def sigBytes (u : U256) : Bytes := trimZero u.toBytes

theorem sigBytes_decode (u : U256) : (sigBytes u).toU256 = u :=
  (trim_spec u.toBytes).1.trans (U256.toU256_toBytes u)

theorem sigBytes_canonical (u : U256) : trimZero (sigBytes u) = sigBytes u :=
  (trim_spec u.toBytes).2

/-- Fill only the signature fields. -/
def signedTx (tx : Transaction) (v : Bool) (r s : U256) : Transaction :=
  { tx with v := v.toNat, r := sigBytes r, s := sigBytes s }

/-- The signature-independent digest. Only used with a proof of type 2. -/
def eip1559SigningHash (tx : Transaction) : U256 := tx.signingHash.getD 0

variable {tx : Transaction} {id : UInt64} {tip cap : Nat}
  {dest : Option Address} {access : AccessList}

/-- All choices of signature fields yield the original fee-market digest. -/
theorem eip1559_signingHash_eq (ht : tx.type = .eip1559 id tip cap dest access)
    (v : Nat) (r s : Bytes) :
    Transaction.signingHash { tx with v := v, r := r, s := s } =
      some (eip1559SigningHash tx) := by
  simp only [eip1559SigningHash, Transaction.signingHash, ht, Option.getD_some]

/-- The canonical signature bytes serialize to the same RLP item as the full
32-byte representation, including when either word starts with zeroes. -/
theorem signedTx_rlp (ht : tx.type = .eip1559 id tip cap dest access)
    (v : Bool) (r s : U256) :
    (signedTx tx v r s).toRlpItem =
      Transaction.toRlpItem { tx with v := v.toNat, r := r.toBytes, s := s.toBytes } := by
  simp only [signedTx, Transaction.toRlpItem, ht, sigBytes_canonical]
  rfl

private theorem half_order :
    (secp256k1.curveOrder.toU256 / 2).toNat = secp256k1.curveOrder / 2 := by decide

private theorem valid_r {r : U256} (hr : 0 < r.toNat ∧ r.toNat < secp256k1.curveOrder) :
    ¬ (r = 0 ∨ secp256k1.curveOrder.toU256 ≤ r) := by
  rw [U256.le_iff_toNat_le_toNat, U256.toNat_toU256_of_lt (by decide)]
  rintro (rfl | h)
  · exact (Nat.ne_of_gt hr.1) U256.toNat_zero
  · exact Nat.not_le.mpr hr.2 h

private theorem valid_s {s : U256} (hs : 0 < s.toNat ∧ s.toNat ≤ secp256k1.curveOrder / 2) :
    ¬ (s = 0 ∨ secp256k1.curveOrder.toU256 / 2 < s) := by
  rw [U256.lt_iff_toNat_lt_toNat, half_order]
  rintro (rfl | h)
  · exact (Nat.ne_of_gt hs.1) U256.toNat_zero
  · exact Nat.not_lt.mpr hs.2 h

/-- The valid parity and scalar bounds discharge Jaune's transaction-level
guards. The only cryptographic input is recovery for the unsigned digest. -/
theorem recoverSender_signedTx (chain : UInt64)
    (ht : tx.type = .eip1559 id tip cap dest access) {v : Bool} {r s : U256}
    {addr : Address} (hr : 0 < r.toNat ∧ r.toNat < secp256k1.curveOrder)
    (hs : 0 < s.toNat ∧ s.toNat ≤ secp256k1.curveOrder / 2)
    (he : secp256k1.recover (eip1559SigningHash tx) v r s = some addr) :
    recoverSender chain (signedTx tx v r s) = .ok addr := by
  have hash : (signedTx tx v r s).signingHash = some (eip1559SigningHash tx) :=
    eip1559_signingHash_eq ht _ _ _
  have hv : v.toNat < 2 := by cases v <;> decide
  have ev : v.toNat.toBool = v := by cases v <;> rfl
  rw [recoverSender, hash]
  simp only [signedTx, sigBytes_decode, valid_r hr, valid_s hs, ↓reduceIte, ht,
    Option.toExcept, Except.assert, hv, ev, he, bind, Except.bind]

end Blanc.Chain.Secp256k1
