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

end Blanc.V4.Proof
