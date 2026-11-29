import Blanc.Lift.UniswapV4.PoolManager.SwapTailPosting
import Blanc.Lift.UniswapV4.PoolManager.SwapCore

/-!
# The halves of a balance delta, as posted and as the statements read them

The manager posts the two halves of a packed balance delta as signed words (`deltaHigh`,
`deltaLow`); the frozen statements read them from a callback's calldata with
`Blanc.V4.balanceDeltaPart`. The two readings agree. A swap that returns has both sides of its
delta in `int128` (the model's `toInt128` casts).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager Blanc.V4

/-- The posted high half is the statements' side-0 part. -/
theorem deltaHigh_toInt (x : U256) : (deltaHigh x).toInt = balanceDeltaPart x.toNat 0 := by
  have lt := U256.toNat_lt x
  unfold deltaHigh
  rw [U256.toInt_arithmeticShiftRight, show (Bytes.toU256 [128]).toNat = 128 by decide, Int.shiftRight_eq_div_pow]
  unfold balanceDeltaPart Blanc.Chain.bits Blanc.CL.wrapI U256.toInt
  rw [ite_eq_left rfl]
  norm_num only
  split <;> split <;> omega

/-- The posted low half is the statements' side-1 part. -/
theorem deltaLow_toInt (x : U256) : (deltaLow x).toInt = balanceDeltaPart x.toNat 1 := by
  have lt := U256.toNat_lt x
  unfold deltaLow
  rw [toInt_sx15, Int.bmod_def]
  unfold balanceDeltaPart Blanc.Chain.bits Blanc.CL.wrapI U256.toInt
  rw [ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  norm_num only
  split <;> split <;> omega

/-- **A returning swap's delta fits `int128` on both sides.** -/
theorem swap_delta_int128 {v : Blanc.CL.PoolView} {q : Blanc.CL.SwapParams} {res : Blanc.CL.SwapResult}
    (h : Blanc.CL.swap v q = .ok res) : Blanc.CL.InI 128 res.delta.1 ∧ Blanc.CL.InI 128 res.delta.2 := by
  unfold Blanc.CL.swap Blanc.CL.swapWith at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
        exact ⟨(by decide : Blanc.CL.InI 128 0), (by decide : Blanc.CL.InI 128 0)⟩
      · split at h
        · cases h
        · split at h
          · cases h
          · dsimp only at h
            split at h
            · cases h
            · cases h
            · split at h
              · cases h
              · rename_i d pairEq
                cases h
                have casts {x y : Int} {a b : Int} (hx : Blanc.CL.toInt128 x = some a)
                    (hy : Blanc.CL.toInt128 y = some b) : Blanc.CL.InI 128 a ∧ Blanc.CL.InI 128 b := by
                  obtain ⟨rfl, inX⟩ := Blanc.CL.toInt128_some hx
                  obtain ⟨rfl, inY⟩ := Blanc.CL.toInt128_some hy
                  exact ⟨inX, inY⟩
                split at pairEq
                · split at pairEq
                  · rename_i hx hy
                    cases pairEq
                    exact casts hx hy
                  · cases pairEq
                · split at pairEq
                  · rename_i hx hy
                    cases pairEq
                    exact casts hx hy
                  · cases pairEq

/-- The packed delta word of a pair of `int128` amounts reads back as the pair. -/
theorem swapDeltaWord_parts {d : Int × Int} (h1 : Blanc.CL.InI 128 d.1) (h2 : Blanc.CL.InI 128 d.2) :
    balanceDeltaPart (swapDeltaWord d).toNat 0 = d.1 ∧ balanceDeltaPart (swapDeltaWord d).toNat 1 = d.2 := by
  obtain ⟨lo1, hi1⟩ := h1
  obtain ⟨lo2, hi2⟩ := h2
  have value : (swapDeltaWord d).toNat =
      (Blanc.CL.wrapU 256 d.1 % 2 ^ 128) * 2 ^ 128 + Blanc.CL.wrapU 256 d.2 % 2 ^ 128 := by
    have masked (y : U256) : (U256.and mask128W y).toNat = y.toNat % 2 ^ 128 := by
      rw [show U256.and mask128W y = y.and mask128W from Blanc.Lift.WordBits.U256.and_comm _ _]
      exact toNat_and_mask128 y
    unfold swapDeltaWord packDelta
    rw [U256.toNat_or, masked, U256.toNat_shiftLeft, wordOfInt_eq_intW, wordOfInt_eq_intW, intW_toNat, intW_toNat]
    have low := Nat.mod_lt (Blanc.CL.wrapU 256 d.2) (Nat.two_pow_pos 128)
    have high : (Blanc.CL.wrapU 256 d.1 <<< 128) % 2 ^ 256 = (Blanc.CL.wrapU 256 d.1 % 2 ^ 128) <<< 128 := by
      rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      omega
    rw [high, ← Nat.shiftLeft_add_eq_or_of_lt low, Nat.shiftLeft_eq]
  have w1 : (Blanc.CL.wrapU 256 d.1 : Int) = d.1 % 2 ^ 256 := by
    unfold Blanc.CL.wrapU
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num only))
  have w2 : (Blanc.CL.wrapU 256 d.2 : Int) = d.2 % 2 ^ 256 := by
    unfold Blanc.CL.wrapU
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num only))
  unfold balanceDeltaPart Blanc.Chain.bits Blanc.CL.wrapI
  rw [value, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  norm_num only at lo1 hi1 lo2 hi2 w1 w2 ⊢
  constructor <;> split <;> omega

end Blanc.V4.Proof
