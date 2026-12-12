import Blanc.Composition.Uniswap.V4.Proof.WithdrawalModifyGas
import Blanc.Uniswap.V4.Proof.ModifyLiquidityCharge

/-!
# The removal's packed delta, read as what is owed

`modifyLiquidity` returns to its caller the sum, side by side, of two packed words: the principal
of the liquidity removed and the fees owed (`PoolManager.joinDeltaWord`). This module reads the
two halves of that sum as the statements' numbers: the principal as `Blanc.CL.principalDown` of the
amount removed, by the stored tick's place against the range, and each half of the sum as the sum
of the halves. Nothing here names a world; `WithdrawalExact.lean` supplies the words.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (intW)

/-- A word's unsigned reading, wrapped to 256 signed bits, is its signed reading. -/
theorem wrapI256_word (w : U256) : Blanc.CL.wrapI 256 w.toNat = w.toInt := by
  have hlt := U256.toNat_lt w
  unfold Blanc.CL.wrapI U256.toInt
  rw [show (256 : Nat) - 1 = 255 from rfl]
  split <;> split <;> omega

/-- The signed low 128 bits of a word: its sixteen-byte sign extension read signed. -/
theorem wrapI128_low (w : U256) :
    Blanc.CL.wrapI 128 (bits w.toNat 0 128) = (U256.signextend 0xf w).toInt := by
  have e := PoolManager.toInt_sx15 w
  rw [show Bytes.toU256 [15] = (0xf : U256) from by decide] at e
  rw [e, ← PoolManager.bmod_toNat_eq w (by decide)]
  have hx := U256.toNat_lt w
  unfold Blanc.CL.wrapI bits Int.bmod
  norm_num only
  split <;> split <;> omega

/-- **The two parts of a `BalanceDelta` word, as its halves read signed**: side 0 is the
arithmetic shift by 128 bits, side 1 the sign extension from sixteen bytes. -/
theorem balanceDeltaPart_word (w : U256) :
    balanceDeltaPart w.toNat 0 = (w.arithmeticShiftRight 128).toInt ∧
      balanceDeltaPart w.toNat 1 = (U256.signextend 0xf w).toInt := by
  unfold balanceDeltaPart
  rw [ite_eq_left rfl, ite_eq_right (by decide), PoolManager.wrapI128_high, wrapI128_low]
  exact ⟨rfl, rfl⟩

/-- A word below `2^127` reads the same signed, as an `int128`. -/
theorem toInt_of_lt_127 {w : U256} (h : w.toNat < 2 ^ 127) :
    w.toInt = (w.toNat : Int) ∧ Blanc.CL.InI 128 w.toInt := by
  unfold Blanc.CL.InI U256.toInt
  rw [show (128 : Nat) - 1 = 127 from rfl]
  split <;> omega

/-- A sign extension from sixteen bytes is an `int128`. -/
theorem inI128_signextend (w : U256) : Blanc.CL.InI 128 (U256.signextend 0xf w).toInt := by
  have e := PoolManager.toInt_sx15 w
  rw [show Bytes.toU256 [15] = (0xf : U256) from by decide] at e
  rw [e]
  exact WordBits.bmod128_bounds w.toInt

/-- A word its sixteen-byte sign extension fixes is an `int128`. -/
theorem inI128_of_signextend_eq {w : U256} (h : U256.signextend 0xf w = w) :
    Blanc.CL.InI 128 w.toInt := by
  have e := inI128_signextend w
  rw [h] at e
  exact e

/-- The high half of a packed pair of `int128`s. -/
theorem packedHigh_toInt {a : U256} (b : U256) (ha : Blanc.CL.InI 128 a.toInt) :
    ((PoolManager.feesDeltaWord a b).arithmeticShiftRight 128).toInt = a.toInt := by
  have h := Blanc.V4.Proof.feesDeltaWord_high b ha
  rw [show (Bytes.toU256 [128]).toNat = 128 from by decide] at h
  exact h

/-- The low half of a packed pair of `int128`s. -/
theorem packedLow_toInt (a : U256) {b : U256} (hb : Blanc.CL.InI 128 b.toInt) :
    (U256.signextend 0xf (PoolManager.feesDeltaWord a b)).toInt = b.toInt := by
  have h := Blanc.V4.Proof.feesDeltaWord_low a hb
  rw [show Bytes.toU256 [15] = (0xf : U256) from by decide] at h
  exact h

/-- **The high half of the returned delta** is the sum of the two words' high halves, when the
sum passed the contract's `int128` check. -/
theorem joinDelta_high_toInt {principal fees : U256}
    (fits : U256.signextend 0xf
        (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128)
    (hP : Blanc.CL.InI 128 (principal.arithmeticShiftRight 128).toInt)
    (hF : Blanc.CL.InI 128 (fees.arithmeticShiftRight 128).toInt) :
    ((PoolManager.joinDeltaWord principal fees).arithmeticShiftRight 128).toInt =
      (principal.arithmeticShiftRight 128).toInt + (fees.arithmeticShiftRight 128).toInt := by
  change ((PoolManager.feesDeltaWord
    (principal.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
      fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat)
    ((Bytes.toU256 [15]).signextend principal +
      (Bytes.toU256 [15]).signextend fees)).arithmeticShiftRight 128).toInt = _
  rw [show (Bytes.toU256 [128]).toNat = 128 from by decide]
  exact (packedHigh_toInt _ (inI128_of_signextend_eq fits)).trans
    (Blanc.V4.Proof.toInt_add_small hP hF)

/-- **The low half of the returned delta** is the sum of the two words' low halves, when the sum
passed the contract's `int128` check. -/
theorem joinDelta_low_toInt {principal fees : U256}
    (fits : U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees) :
    (U256.signextend 0xf (PoolManager.joinDeltaWord principal fees)).toInt =
      (U256.signextend 0xf principal).toInt + (U256.signextend 0xf fees).toInt := by
  change (U256.signextend 0xf (PoolManager.feesDeltaWord
    (principal.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
      fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat)
    ((Bytes.toU256 [15]).signextend principal +
      (Bytes.toU256 [15]).signextend fees))).toInt = _
  rw [show Bytes.toU256 [15] = (0xf : U256) from by decide]
  exact (packedLow_toInt _ (inI128_of_signextend_eq fits)).trans
    (Blanc.V4.Proof.toInt_add_small (inI128_signextend principal) (inI128_signextend fees))

/-- **The principal word of a removal, read as the statements' principal.** The walk's three
routes, by the stored tick's place against the range, hold the contract's signed amounts for the
delta `−x`; each half of the packed word is `Blanc.CL.principalDown` of `x` on its side. -/
theorem removalPrincipal_toInt {x : Nat} (hx : 0 < x) (small : x ≤ 2 ^ 127)
    {lo hi : Int} (loMin : -887272 ≤ lo) (ordered : lo < hi) (hiMax : hi ≤ 887272)
    {pl ph : Nat} (hpl : pl = Blanc.CL.TickMath.sqrtPriceAtTick lo)
    (hph : ph = Blanc.CL.TickMath.sqrtPriceAtTick hi)
    {dI : Int} (hd : dI = -(x : Int)) {tk loW upW : Int} (hlo : loW = lo) (hup : upW = hi)
    {sqrtP : Nat} (sqrtLt : sqrtP < 2 ^ 160) {a0 a1 : U256}
    (below : tk < loW →
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pl ph dI = some a0.toInt ∧
        Blanc.CL.toInt128 a0.toInt = some a0.toInt)
    (inside : ¬ tk < loW → tk < upW →
      0 < sqrtP ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP ph dI = some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pl sqrtP dI = some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt)
    (above : ¬ tk < loW → ¬ tk < upW →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pl ph dI = some a1.toInt ∧
        Blanc.CL.toInt128 a1.toInt = some a1.toInt) :
    let principal := if tk < loW then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tk < upW then PoolManager.feesDeltaWord a0 a1
      else PoolManager.mask128W.and a1
    Blanc.CL.InI 128 (principal.arithmeticShiftRight 128).toInt ∧
    (principal.arithmeticShiftRight 128).toInt =
      (Blanc.CL.principalDown 0 x lo hi sqrtP tk : Int) ∧
    (U256.signextend 0xf principal).toInt = (Blanc.CL.principalDown 1 x lo hi sqrtP tk : Int) := by
  subst hlo hup hd hpl hph
  intro principal
  have plPos := Blanc.CL.TickMath.sqrtPriceAtTick_pos loW
  have phPos := Blanc.CL.TickMath.sqrtPriceAtTick_pos upW
  have plLt := Blanc.CL.TickMath.sqrtPriceAtTick_lt_two_pow_160 loMin (by omega : loW ≤ 887272)
  have phLt := Blanc.CL.TickMath.sqrtPriceAtTick_lt_two_pow_160 (by omega : -887272 ≤ upW) hiMax
  have dAbs : (-(x : Int)).natAbs < 2 ^ 128 := by omega
  have dNeg : -(x : Int) < 0 := by omega
  have zeroIn : Blanc.CL.InI 128 (0 : U256).toInt := by decide
  have zeroInt : (0 : U256).toInt = 0 := by decide
  have amt0 : ∀ {p q : Nat} {r : Int}, 0 < min p q →
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned p q (-(x : Int)) = some r →
      r = (Blanc.CL.amount0Down x p q : Int) := by
    intro p q r hA h
    have e := Blanc.CL.getAmount0DeltaSigned_eq hA dAbs h
    rw [ite_eq_left dNeg, Int.natAbs_neg, Int.natAbs_natCast] at e
    exact e
  have amt1 : ∀ {p q : Nat} {r : Int}, p < 2 ^ 160 → q < 2 ^ 160 →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned p q (-(x : Int)) = some r →
      r = (Blanc.CL.amount1Down x p q : Int) := by
    intro p q r hp hq h
    have e := Blanc.CL.getAmount1DeltaSigned_eq hp hq dAbs h
    rw [ite_eq_left dNeg, Int.natAbs_neg, Int.natAbs_natCast] at e
    exact e
  by_cases h1 : tk < loW
  · obtain ⟨m0, i0⟩ := below h1
    have hp : principal = PoolManager.feesDeltaWord a0 0 := by
      dsimp only [principal]
      rw [ite_eq_left h1, PoolManager.feesDeltaWord_zero_right]
    have in0 := (Blanc.CL.toInt128_some i0).2
    have pd0 : Blanc.CL.principalDown 0 x loW upW sqrtP tk =
        Blanc.CL.amount0Down x (Blanc.CL.TickMath.sqrtPriceAtTick loW)
          (Blanc.CL.TickMath.sqrtPriceAtTick upW) := by
      unfold Blanc.CL.principalDown
      dsimp only
      rw [ite_eq_left rfl, ite_eq_left h1]
    have pd1 : Blanc.CL.principalDown 1 x loW upW sqrtP tk = 0 := by
      unfold Blanc.CL.principalDown
      dsimp only
      rw [ite_eq_right (by decide), ite_eq_left h1]
    rw [hp, packedHigh_toInt 0 in0, packedLow_toInt a0 zeroIn, pd0, pd1, zeroInt]
    exact ⟨in0, amt0 (lt_min plPos phPos) m0, rfl⟩
  · by_cases h2 : tk < upW
    · obtain ⟨sp, m0, m1, i0, i1⟩ := inside h1 h2
      have hp : principal = PoolManager.feesDeltaWord a0 a1 := by
        dsimp only [principal]
        rw [ite_eq_right h1, ite_eq_left h2]
      have in0 := (Blanc.CL.toInt128_some i0).2
      have in1 := (Blanc.CL.toInt128_some i1).2
      have pd0 : Blanc.CL.principalDown 0 x loW upW sqrtP tk =
          Blanc.CL.amount0Down x sqrtP (Blanc.CL.TickMath.sqrtPriceAtTick upW) := by
        unfold Blanc.CL.principalDown
        dsimp only
        rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_left h2]
      have pd1 : Blanc.CL.principalDown 1 x loW upW sqrtP tk =
          Blanc.CL.amount1Down x (Blanc.CL.TickMath.sqrtPriceAtTick loW) sqrtP := by
        unfold Blanc.CL.principalDown
        dsimp only
        rw [ite_eq_right (by decide), ite_eq_right h1, ite_eq_left h2]
      rw [hp, packedHigh_toInt a1 in0, packedLow_toInt a0 in1, pd0, pd1]
      exact ⟨in0, amt0 (lt_min sp phPos) m0, amt1 plLt sqrtLt m1⟩
    · obtain ⟨m1, i1⟩ := above h1 h2
      have hp : principal = PoolManager.feesDeltaWord 0 a1 := by
        dsimp only [principal]
        rw [ite_eq_right h1, ite_eq_right h2, PoolManager.feesDeltaWord_zero_left]
      have in1 := (Blanc.CL.toInt128_some i1).2
      have pd0 : Blanc.CL.principalDown 0 x loW upW sqrtP tk = 0 := by
        unfold Blanc.CL.principalDown
        dsimp only
        rw [ite_eq_left rfl, ite_eq_right h1, ite_eq_right h2]
      have pd1 : Blanc.CL.principalDown 1 x loW upW sqrtP tk =
          Blanc.CL.amount1Down x (Blanc.CL.TickMath.sqrtPriceAtTick loW)
            (Blanc.CL.TickMath.sqrtPriceAtTick upW) := by
        unfold Blanc.CL.principalDown
        dsimp only
        rw [ite_eq_right (by decide), ite_eq_right h1, ite_eq_right h2]
      rw [hp, packedHigh_toInt a1 zeroIn, packedLow_toInt 0 in1, pd0, pd1, zeroInt]
      exact ⟨zeroIn, rfl, amt1 plLt phLt m1⟩

/-- **The fee word of a removal, read as the statements' fees owed**: the contract's
`mulDiv(inside − last, liquidity, 2^128)` on words is `Blanc.CL.feesOwed` on their readings, an
`int128` read the same signed. -/
theorem removalFee_toInt {inside last liq : U256}
    (fits : (inside - last).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127) :
    (PoolManager.GasModify.feeMulDivWord (inside - last) liq).toInt =
        (Blanc.CL.feesOwed inside.toNat last.toNat liq.toNat : Int) ∧
      Blanc.CL.InI 128 (PoolManager.GasModify.feeMulDivWord (inside - last) liq).toInt := by
  have e := PoolManager.GasModify.feeMulDivWord_toNat fits
  have b := toInt_of_lt_127 (w := PoolManager.GasModify.feeMulDivWord (inside - last) liq)
    (by rw [e]; exact fits)
  refine ⟨?_, b.2⟩
  rw [b.1, e, PoolManager.toNat_sub_eq_subW]
  rfl

end Blanc.V4
