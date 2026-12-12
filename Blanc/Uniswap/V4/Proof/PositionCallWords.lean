import Blanc.Uniswap.V4.Proof.OwedEncoding
import Blanc.Uniswap.V4.LiquidityCall

/-! Decoding the same position fields in every liquidity call. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

theorem calldataWord_succ_of {s z rest : Bytes} (hs : s.length = 4) (hz : z.length = 32) (k : Nat) :
    calldataWord (s ++ (z ++ rest)) (k + 1) = calldataWord (s ++ rest) k := by
  have e : (s ++ (z ++ rest)).drop (4 + 32 * (k + 1)) = (s ++ rest).drop (4 + 32 * k) := by
    rw [show 4 + 32 * (k + 1) = s.length + (z.length + 32 * k) by omega,
      show 4 + 32 * k = s.length + 32 * k by omega]
    simp only [List.drop_append, Nat.add_sub_cancel_left, List.drop_eq_nil_of_le, Nat.le_add_right,
      List.nil_append]
  unfold calldataWord
  rw [e]

theorem calldataWord_zero_of {s rest : Bytes} (hs : s.length = 4) (y : U256) :
    calldataWord (s ++ (y.toBytes ++ rest)) 0 = y.toNat := by
  unfold calldataWord
  rw [Nat.mul_zero, Nat.add_zero, List.drop_left' hs, List.append_assoc,
    List.take_left' (U256.length_toBytes y), U256.toU256_toBytes]

/-- An `int24` written as a two's-complement word reads back through its low 24 bits. -/
theorem ofInt_bits_intWord (x : TickIndex) :
    TickIndex.ofInt ((bits (Nat.toU256 (Blanc.CL.wrapU 256 x.val)).toNat 0 24 : Nat) : Int) = x := by
  apply Subtype.ext
  rw [U256.toNat_toU256_of_lt (Blanc.CL.wrapU_lt 256 _)]
  unfold TickIndex.ofInt bits
  simp only [pow_zero, Nat.div_one]
  have hm : ((Blanc.CL.wrapU 256 x.val % 2 ^ 24 : Nat) : Int) = x.val % (2 ^ 24 : Int) := by
    rw [Int.natCast_emod, Blanc.CL.wrapU_emod]
    exact Int.emod_emod_of_dvd _ ⟨2 ^ 232, by norm_num only⟩
  show Blanc.CL.wrapI 24 _ = x.val
  rw [hm]
  calc Blanc.CL.wrapI 24 (x.val % (2 ^ 24 : Int)) = Blanc.CL.wrapI 24 x.val := by
        unfold Blanc.CL.wrapI; rw [Int.emod_emod_of_dvd _ (dvd_refl _)]
    _ = x.val := Blanc.CL.wrapI_of_inI (by norm_num only) x.property

theorem sel_drop_length : ((wordOf selModifyLiquidity).drop 28).length = 4 := by
  simp only [List.length_drop, wordOf, U256.length_toBytes]

end Blanc.V4.Proof
