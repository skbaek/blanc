import Blanc.Uniswap.V4.Proof.ModifyLiquidityTicksRefine

/-!
# `modifyLiquidity`'s packed deltas read as the model's charge

The body packs the principal amounts and the fees owed each as a `BalanceDelta` word
(`feesDeltaWord`: side 0 in the high, side 1 in the low 128 bits) and adds them side by side
(`liquidity_delta_toAfter`: the arithmetic shift for side 0, `SIGNEXTEND 15` for side 1, each sum
checked by `toInt128`). `feesDeltaWord_high`, `feesDeltaWord_low` read a packed word back, and
`deltaSums_model` reads the two checked sums as the model's `addDelta128`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

theorem feesDeltaWord_toNat (x y : U256) :
    (feesDeltaWord x y).toNat = x.toNat % 2 ^ 128 * 2 ^ 128 + y.toNat % 2 ^ 128 := by
  have lowY : (mask128W.and y).toNat = y.toNat % 2 ^ 128 := by
    rw [U256.toNat_and, Nat.and_comm, ← U256.toNat_and, toNat_and_mask128]
  have shift : (x <<< (Bytes.toU256 [128]).toNat).toNat = (x.toNat % 2 ^ 128) <<< 128 := by
    rw [U256.toNat_shiftLeft, show (Bytes.toU256 [128]).toNat = 128 by decide, Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    omega
  unfold feesDeltaWord
  rw [U256.toNat_or, lowY, shift,
    ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.shiftLeft_eq]

/-- The high side of a packed delta reads back an `int128`. -/
theorem feesDeltaWord_high {x : U256} (y : U256) (hx : Blanc.CL.InI 128 x.toInt) :
    ((feesDeltaWord x y).arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt = x.toInt := by
  rw [U256.toInt_arithmeticShiftRight, Int.shiftRight_eq_div_pow, show (Bytes.toU256 [128]).toNat = 128 by decide]
  have e := feesDeltaWord_toNat x y
  have lt := U256.toNat_lt x
  have lt' := U256.toNat_lt (feesDeltaWord x y)
  unfold Blanc.CL.InI at hx
  norm_num only at hx
  generalize (feesDeltaWord x y) = w at e lt'
  unfold U256.toInt at hx ⊢
  split at hx <;> split <;> omega

/-- The low side of a packed delta reads back an `int128`. -/
theorem feesDeltaWord_low (x : U256) {y : U256} (hy : Blanc.CL.InI 128 y.toInt) :
    ((Bytes.toU256 [15]).signextend (feesDeltaWord x y)).toInt = y.toInt := by
  rw [toInt_sx15, ← bmod_toNat_eq _ (by decide), feesDeltaWord_toNat]
  have lt := U256.toNat_lt y
  unfold Blanc.CL.InI at hy
  norm_num only at hy
  unfold Int.bmod
  dsimp only
  unfold U256.toInt at hy ⊢
  split at hy <;> split <;> omega

theorem toInt_add_small {x y : U256} (hx : Blanc.CL.InI 128 x.toInt) (hy : Blanc.CL.InI 128 y.toInt) :
    (x + y).toInt = x.toInt + y.toInt := by
  rw [Blanc.Lift.WordBits.U256.toInt_add]
  unfold Blanc.CL.InI at hx hy
  norm_num only at hx hy
  exact bmod_eq_self (k := 256) (by decide) (by norm_num only; omega) (by norm_num only; omega)

/-- **The two checked sums are the model's `addDelta128`** of the principal amounts and the fees. -/
theorem deltaSums_model {a0 a1 c0 c1 : U256} (h0 : Blanc.CL.InI 128 a0.toInt) (h1 : Blanc.CL.InI 128 a1.toInt)
    (f0 : c0.toNat < 2 ^ 127) (f1 : c1.toNat < 2 ^ 127)
    (cast0 : Blanc.CL.toInt128 ((feesDeltaWord a0 a1).arithmeticShiftRight (Bytes.toU256 [128]).toNat +
        (feesDeltaWord c0 c1).arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt =
      some ((feesDeltaWord a0 a1).arithmeticShiftRight (Bytes.toU256 [128]).toNat +
        (feesDeltaWord c0 c1).arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt)
    (cast1 : Blanc.CL.toInt128 ((Bytes.toU256 [15]).signextend (feesDeltaWord a0 a1) +
        (Bytes.toU256 [15]).signextend (feesDeltaWord c0 c1)).toInt =
      some ((Bytes.toU256 [15]).signextend (feesDeltaWord a0 a1) +
        (Bytes.toU256 [15]).signextend (feesDeltaWord c0 c1)).toInt) :
    Blanc.CL.Model.addDelta128 (a0.toInt, a1.toInt) ((c0.toNat : Int), (c1.toNat : Int)) =
      some (((feesDeltaWord a0 a1).arithmeticShiftRight (Bytes.toU256 [128]).toNat +
          (feesDeltaWord c0 c1).arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt,
        ((Bytes.toU256 [15]).signextend (feesDeltaWord a0 a1) +
          (Bytes.toU256 [15]).signextend (feesDeltaWord c0 c1)).toInt) := by
  have i0 : c0.toInt = c0.toNat := toInt_of_toNat_lt (by omega)
  have i1 : c1.toInt = c1.toNat := toInt_of_toNat_lt (by omega)
  have g0 : Blanc.CL.InI 128 c0.toInt := by rw [i0]; unfold Blanc.CL.InI; norm_num only; omega
  have g1 : Blanc.CL.InI 128 c1.toInt := by rw [i1]; unfold Blanc.CL.InI; norm_num only; omega
  have hi : ((feesDeltaWord a0 a1).arithmeticShiftRight (Bytes.toU256 [128]).toNat +
      (feesDeltaWord c0 c1).arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt = a0.toInt + c0.toNat := by
    rw [toInt_add_small (by rw [feesDeltaWord_high _ h0]; exact h0) (by rw [feesDeltaWord_high _ g0]; exact g0),
      feesDeltaWord_high _ h0, feesDeltaWord_high _ g0, i0]
  have lo : ((Bytes.toU256 [15]).signextend (feesDeltaWord a0 a1) +
      (Bytes.toU256 [15]).signextend (feesDeltaWord c0 c1)).toInt = a1.toInt + c1.toNat := by
    rw [toInt_add_small (by rw [feesDeltaWord_low _ h1]; exact h1) (by rw [feesDeltaWord_low _ g1]; exact g1),
      feesDeltaWord_low _ h1, feesDeltaWord_low _ g1, i1]
  rw [hi] at cast0 ⊢
  rw [lo] at cast1 ⊢
  unfold Blanc.CL.Model.addDelta128
  dsimp only
  rw [cast0, cast1]

end Blanc.V4.Proof
