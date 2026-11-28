import Blanc.Uniswap.V4.Proof.BookFacts
import Blanc.Chain.AddrWords

/-!
# Owed (encoding): the pool-id preimage reads back its key

The five words hashed to form a pool id determine the pool key. The fee and solvency proofs
use the same decoder and round-trip theorem.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The first word of a string that begins with a 32-byte word is that word. -/
theorem wordAt_toBytes_append (y : U256) (rest : Bytes) : wordAt (y.toBytes ++ rest) 0 = y.toNat := by
  unfold wordAt
  rw [Nat.mul_zero, List.drop_zero, List.take_left' (U256.length_toBytes y), U256.toU256_toBytes]

/-- Past a leading 32-byte word, the words shift by one. -/
theorem wordAt_append_succ {z : Bytes} (hz : z.length = 32) (rest : Bytes) (i : Nat) :
    wordAt (z ++ rest) (i + 1) = wordAt rest i := by
  unfold wordAt
  rw [show 32 * (i + 1) = 32 + 32 * i by omega, ← List.drop_drop, List.drop_left' hz]

/-- An address word reads back, through `wordAddr`, as the address. -/
theorem wordAddr_addrWord_toNat (a : Address) : wordAddr a.toU256.toNat = a :=
  wordAddr_toNat a

/-- **Owed (encoding): the id preimage is 160 bytes and reads back as its key.** -/
def KeyOfPreStatement : Prop := ∀ k : PoolKey, k.idPre.length = 160 ∧ keyOfPre k.idPre = k

/-- **`KeyOfPreStatement`** (history part E's owed encoding fact): the id preimage is 160 bytes
and `keyOfPre` reads it back as its key. -/
theorem keyOfPre_holds : KeyOfPreStatement := by
  intro k
  have l32 : ∀ y : U256, y.toBytes.length = 32 := U256.length_toBytes
  refine ⟨?_, ?_⟩
  · simp only [PoolKey.idPre, addrWord, intWord, wordOf, List.length_append, l32]
  · have e : k.idPre = k.currency0.toU256.toBytes ++ (k.currency1.toU256.toBytes ++
        ((Nat.toU256 k.fee.val).toBytes ++ ((Nat.toU256 (Blanc.CL.wrapU 256 k.tickSpacing.val)).toBytes ++
          k.hooks.toU256.toBytes))) := by
      simp only [PoolKey.idPre, addrWord, intWord, wordOf, List.append_assoc]
    have w0 : wordAt k.idPre 0 = k.currency0.toU256.toNat := by rw [e, wordAt_toBytes_append]
    have w1 : wordAt k.idPre 1 = k.currency1.toU256.toNat := by
      rw [e, wordAt_append_succ (l32 _), wordAt_toBytes_append]
    have w2 : wordAt k.idPre 2 = (Nat.toU256 k.fee.val).toNat := by
      rw [e, wordAt_append_succ (l32 _), wordAt_append_succ (l32 _), wordAt_toBytes_append]
    have w3 : wordAt k.idPre 3 = (Nat.toU256 (Blanc.CL.wrapU 256 k.tickSpacing.val)).toNat := by
      rw [e, wordAt_append_succ (l32 _), wordAt_append_succ (l32 _), wordAt_append_succ (l32 _),
        wordAt_toBytes_append]
    have w4 : wordAt k.idPre 4 = k.hooks.toU256.toNat := by
      rw [e, wordAt_append_succ (l32 _), wordAt_append_succ (l32 _), wordAt_append_succ (l32 _),
        wordAt_append_succ (l32 _)]
      unfold wordAt
      rw [Nat.mul_zero, List.drop_zero, List.take_of_length_le (le_of_eq (l32 _)), U256.toU256_toBytes]
    have hfee : k.fee.val < 2 ^ 256 := lt_trans k.fee.isLt (by norm_num only)
    have htick : Blanc.CL.wrapI 24 ((Blanc.CL.wrapU 256 k.tickSpacing.val : Nat) : Int) =
        k.tickSpacing.val := by
      rw [Blanc.CL.wrapU_emod]
      have hm : k.tickSpacing.val % (2 ^ 256 : Int) % (2 ^ 24 : Int) = k.tickSpacing.val % (2 ^ 24 : Int) :=
        Int.emod_emod_of_dvd _ ⟨2 ^ 232, by norm_num only⟩
      calc Blanc.CL.wrapI 24 (k.tickSpacing.val % (2 ^ 256 : Int))
          = Blanc.CL.wrapI 24 k.tickSpacing.val := by unfold Blanc.CL.wrapI; rw [hm]
        _ = k.tickSpacing.val := Blanc.CL.wrapI_of_inI (by norm_num only) k.tickSpacing.property
    cases k with
    | mk c0 c1 fee ts hk =>
      simp only [keyOfPre, w0, w1, w2, w3, w4, wordAddr_addrWord_toNat, PoolKey.mk.injEq, true_and, and_true]
      refine ⟨?_, ?_⟩
      · apply Fin.ext
        simp only [U256.toNat_toU256_of_lt hfee]
        exact Nat.mod_eq_of_lt fee.isLt
      · apply Subtype.ext
        simp only [TickIndex.ofInt, U256.toNat_toU256_of_lt (Blanc.CL.wrapU_lt 256 _)]
        exact htick

end Blanc.V4.Proof
