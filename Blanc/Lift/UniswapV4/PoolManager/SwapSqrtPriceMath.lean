import Blanc.Lift.UniswapV4.PoolManager.SwapFullMath

/-!
# `SqrtPriceMath` on the bytes (`c201`, `c178`–`c181`, `c183`, `c192`)

Proves the bytecode specifications of the `SqrtPriceMath` entries carried by `IterRules`:
* `c201_spec`: `FullMath.mulDiv(x, y, Q96)` (`t_5810_c201`), used by `getAmount1Delta`;
* `c179_spec`, `c180_spec`: `SqrtPriceMath.getAmount1Delta(a, b, L, true/false)`;
* `c178_spec`, `c181_spec`: `SqrtPriceMath.getAmount0Delta(a, b, L, true/false)` via `c118`/`c120`;
* `c183_spec`, `c192_spec`: `SqrtPriceMath.getNextSqrtPriceFromAmount0RoundingUp(p, L, amt, true/false)` via `c121`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.CL.SqrtPriceMath

/-! ### Shared word constants and arithmetic lemmas -/

def mask128Shl96W : U256 :=
  Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem mask128Shl96W_def :
    Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = mask128Shl96W := rfl

private theorem mask128Shl96W_toNat : mask128Shl96W.toNat = (2 ^ 128 - 1) * 2 ^ 96 := by decide

private theorem toNat_mul_q96 {L : U256} (hL : L.toNat < 2 ^ 128) :
    (L * q96W).toNat = L.toNat * 2 ^ 96 := by
  have h224 : (2 ^ 128 : Nat) * 2 ^ 96 = 2 ^ 224 := by decide
  have h256 : (2 ^ 224 : Nat) < 2 ^ 256 := by decide
  rw [U256.toNat_mul, q96W_toNat, show q96 = 2 ^ 96 from rfl, Nat.lowBits_eq,
    Nat.mod_eq_of_lt (by omega)]

theorem mask128Shl96_and {L : U256} (hL : L.toNat < 2 ^ 128) :
    U256.and mask128Shl96W (L <<< (Bytes.toU256 [96]).toNat) = L * q96W := by
  have h224 : L.toNat * 2 ^ 96 < 2 ^ 224 := by
    have : (2 ^ 128 : Nat) * 2 ^ 96 = 2 ^ 224 := by decide
    omega
  have h256 : (2 ^ 224 : Nat) < 2 ^ 256 := by decide
  have h96 : (Bytes.toU256 [96]).toNat = 96 := by decide
  have hsh : (L <<< (Bytes.toU256 [96]).toNat).toNat = L.toNat * 2 ^ 96 := by
    rw [U256.toNat_shiftLeft, h96, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have hmul := toNat_mul_q96 hL
  apply U256.toNat_inj
  rw [U256.toNat_and, mask128Shl96W_toNat, hsh, hmul]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  by_cases hhi : i < 224
  · by_cases hlo : i < 96
    · have hf : (L.toNat * 2 ^ 96).testBit i = false := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_false (by omega), Bool.false_and]
      rw [hf, Bool.and_false]
    · have hm : ((2 ^ 128 - 1) * 2 ^ 96).testBit i = true := by
        rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
        have hlt128 : ∀ j < 128, (2 ^ 128 - 1).testBit j = true := by decide
        exact hlt128 (i - 96) (by omega)
      rw [hm, Bool.true_and]
  · have hf : (L.toNat * 2 ^ 96).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h224 (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hf, Bool.and_false]

theorem and_mask128Shl96 {L : U256} (hL : L.toNat < 2 ^ 128) :
    U256.and (L <<< (Bytes.toU256 [96]).toNat) mask128Shl96W = L * q96W := by
  change (L <<< (Bytes.toU256 [96]).toNat) &&& mask128Shl96W = L * q96W
  rw [U256.and_comm]
  exact mask128Shl96_and hL

private theorem encode_allOnes : encode maxU256 = BitVec.allOnes 256 := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_allOnes]
  decide

private theorem sar255_eq_of_lt160 {x y : U256} (hx : x.toNat < 2 ^ 160) (hy : y.toNat < 2 ^ 160) :
    ((x - y).arithmeticShiftRight (Bytes.toU256 [255]).toNat = 0 ∧ y.toNat ≤ x.toNat) ∨
      ((x - y).arithmeticShiftRight (Bytes.toU256 [255]).toNat = maxU256 ∧ x.toNat < y.toNat) := by
  have h255 : (Bytes.toU256 [255]).toNat = 255 := by decide
  have h160 : (2 ^ 160 : Nat) < 2 ^ 255 := by decide
  have hpow255 : (2 ^ 255 : Nat) * 2 = 2 ^ 256 := by decide
  rw [h255]
  by_cases hle : y.toNat ≤ x.toNat
  · left
    refine ⟨?_, hle⟩
    have hsub : (x - y).toNat = x.toNat - y.toNat := by
      have hx' := U256.toNat_lt x
      have hy' := U256.toNat_lt y
      rw [← encode_toNat, encode_sub, BitVec.toNat_sub, encode_toNat, encode_toNat,
        show 2 ^ 256 - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ 256 by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hlt255 : (x - y).toNat < 2 ^ 255 := by omega
    have hti : (x - y).toInt = ((x - y).toNat : Int) := toInt_of_toNat_lt hlt255
    apply U256.toInt_inj
    rw [U256.toInt_arithmeticShiftRight, hti, show (0 : U256).toInt = 0 from rfl,
      Int.shiftRight_eq_div_pow, show ((2 ^ 255 : Nat) : Int) = 2 ^ 255 from rfl]
    exact Int.ediv_eq_zero_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr hlt255)
  · right
    have hlt : x.toNat < y.toNat := by omega
    refine ⟨?_, hlt⟩
    have hsub : (x - y).toNat = 2 ^ 256 + x.toNat - y.toNat := by
      have hx' := U256.toNat_lt x
      have hy' := U256.toNat_lt y
      rw [← encode_toNat, encode_sub, BitVec.toNat_sub, encode_toNat, encode_toNat,
        Nat.mod_eq_of_lt (by omega)]
      omega
    have hge255 : 2 ^ 255 ≤ (x - y).toNat := by omega
    have hti : (x - y).toInt = ((x - y).toNat : Int) - 2 ^ 256 := by
      unfold U256.toInt
      rw [ite_eq_right (by omega)]
    have hlt256 := U256.toNat_lt (x - y)
    have hneg : -2 ^ 255 ≤ (x - y).toInt ∧ (x - y).toInt < 0 := by
      have : ((x - y).toNat : Int) < (2 ^ 256 : Nat) := Int.ofNat_lt.mpr hlt256
      have : (2 ^ 255 : Int) ≤ ((x - y).toNat : Int) := Int.ofNat_le.mpr hge255
      omega
    have hediv : (x - y).toInt / 2 ^ 255 = -1 := by omega
    apply U256.toInt_inj
    rw [U256.toInt_arithmeticShiftRight, Int.shiftRight_eq_div_pow,
      show ((2 ^ 255 : Nat) : Int) = 2 ^ 255 from rfl, hediv]
    decide

theorem toNat_absDiff_word {x y : U256} (hx : x.toNat < 2 ^ 160) (hy : y.toNat < 2 ^ 160) :
    (((x - y).arithmeticShiftRight (Bytes.toU256 [255]).toNat + (x - y)).xor
      ((x - y).arithmeticShiftRight (Bytes.toU256 [255]).toNat)).toNat = absDiff x.toNat y.toNat := by
  unfold absDiff
  rcases sar255_eq_of_lt160 hx hy with ⟨hm, hle⟩ | ⟨hm, hlt⟩
  · rw [hm, show (0 : U256) + (x - y) = x - y by rw [U256.add_comm, U256.add_zero],
      show ((x - y).xor 0) = x - y by
        apply U256.toNat_inj
        rw [U256.toNat_xor, show (0 : U256).toNat = 0 from rfl, Nat.xor_zero],
      toNat_sub_of_le hle]
    omega
  · rw [hm]
    have hxor : ((maxU256 + (x - y)).xor maxU256) = y - x := by
      have hm1 : (maxU256 + (x - y)).toNat = 2 ^ 256 + x.toNat - y.toNat - 1 := by
        have hx' := U256.toNat_lt x
        have hy' := U256.toNat_lt y
        have hsub : (x - y).toNat = 2 ^ 256 + x.toNat - y.toNat := by
          rw [← encode_toNat, encode_sub, BitVec.toNat_sub, encode_toNat, encode_toNat,
            Nat.mod_eq_of_lt (by omega)]
          omega
        rw [toNat_add_lt, show maxU256.toNat = 2 ^ 256 - 1 by decide, hsub]
        have hsum : 2 ^ 256 - 1 + (2 ^ 256 + x.toNat - y.toNat) =
            (2 ^ 256 + x.toNat - y.toNat - 1) + 2 ^ 256 := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hnot_all : ∀ a : BitVec 256, a ^^^ BitVec.allOnes 256 = ~~~a := by
        intro a
        apply BitVec.eq_of_getLsbD_eq
        intro i hi
        rw [BitVec.getLsbD_xor, BitVec.getLsbD_allOnes, BitVec.getLsbD_not,
          decide_eq_true hi, Bool.xor_true, Bool.true_and]
      apply U256.eq_of_encode
      rw [encode_xor, encode_allOnes, hnot_all]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_not, encode_toNat, hm1, encode_toNat, toNat_sub_of_le (Nat.le_of_lt hlt)]
      omega
    rw [hxor, toNat_sub_of_le (Nat.le_of_lt hlt)]
    omega

theorem toNat_divRoundingUp_word {x y : U256} (hy : y ≠ 0) (hlt : x.toNat / y.toNat + 1 < 2 ^ 256) :
    (((x % y).eqCheck 0).eqCheck 0 + x / y).toNat =
      Blanc.CL.UnsafeMath.divRoundingUp x.toNat y.toNat := by
  have hy0 : y.toNat ≠ 0 := fun h => hy (U256.toNat_inj _ _ (by rw [h]; rfl))
  rw [Blanc.CL.UnsafeMath.divRoundingUp_eq_ceilDiv hy0, ceilDiv]
  rw [toNat_add_lt, U256.toNat_div hy]
  by_cases hmod : x.toNat % y.toNat = 0
  · have hm0 : x % y = 0 := U256.toNat_inj _ _ (by rw [U256.toNat_mod hy, hmod]; rfl)
    have heq : ((x % y).eqCheck 0).eqCheck 0 = 0 := by rw [hm0]; decide
    rw [heq, show (0 : U256).toNat = 0 from rfl, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega), ite_eq_left hmod, Nat.add_zero]
  · have hm0 : x % y ≠ 0 := fun h => hmod (by rw [← U256.toNat_mod hy, h]; rfl)
    have heq : ((x % y).eqCheck 0).eqCheck 0 = 1 := by
      have h1 : (x % y).eqCheck 0 = 0 := U256.eqCheck_eq_zero_iff.mpr hm0
      rw [h1]; decide
    rw [heq, show (1 : U256).toNat = 1 from rfl, ite_eq_right hmod, Nat.add_comm 1, Nat.mod_eq_of_lt hlt]

theorem toNat_divRoundingUp_word_comm {x y : U256} (hy : y ≠ 0) (hlt : x.toNat / y.toNat + 1 < 2 ^ 256) :
    (x / y + ((x % y).eqCheck 0).eqCheck 0).toNat =
      Blanc.CL.UnsafeMath.divRoundingUp x.toNat y.toNat := by
  rw [U256.add_comm]
  exact toNat_divRoundingUp_word hy hlt

/-! ### `c201`: `FullMath.mulDiv(x, y, Q96)` -/

def c201Spec : Prop :=
  EntryRule2 t_5810_c201 (fun _ _ => True) fun x y r =>
    Blanc.CL.FullMath.mulDiv x.toNat y.toNat q96 = some r.toNat

private theorem mulDiv_q96_formula (a b : U256)
    (hlt : a.toNat * b.toNat / 2 ^ 256 < 2 ^ 96) :
    let p0 := a * b
    let p1 := U256.mulmod a b maxU256 - p0 - (U256.mulmod a b maxU256).ltCheck p0
    let rem := U256.mulmod a b q96W
    let p1' := p1 - rem.gtCheck p0
    let p0' := p0 - rem
    (U256.or (p0' >>> (Bytes.toU256 [96]).toNat) (p1' <<< (Bytes.toU256 [160]).toNat)).toNat =
      a.toNat * b.toNat / q96 := by
  intro p0 p1 rem p1' p0'
  have hsub := sub512_rem a b q96W q96W_ne_zero (by rw [q96W_toNat]; exact hlt)
  dsimp only at hsub
  change p1'.toNat * 2 ^ 256 + p0'.toNat = q96W.toNat * (a.toNat * b.toNat / q96W.toNat) at hsub
  have hsh96 : (p0' >>> (Bytes.toU256 [96]).toNat).toNat = p0'.toNat / 2 ^ 96 := by
    rw [U256.toNat_shiftRight, show (Bytes.toU256 [96]).toNat = 96 by decide, Nat.shiftRight_eq_div_pow]
  have hsh160 : (p1' <<< (Bytes.toU256 [160]).toNat).toNat = (p1'.toNat * 2 ^ 160) % 2 ^ 256 := by
    rw [U256.toNat_shiftLeft, show (Bytes.toU256 [160]).toNat = 160 by decide, Nat.shiftLeft_eq]
  have hp1'_lt : p1'.toNat < 2 ^ 96 := by
    have hmul_le : q96W.toNat * (a.toNat * b.toNat / q96W.toNat) ≤ a.toNat * b.toNat := by
      rw [q96W_toNat, show q96 = 2 ^ 96 from rfl]
      exact Nat.mul_div_le _ _
    have hp1'_le : p1'.toNat ≤ a.toNat * b.toNat / 2 ^ 256 := by
      rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos 256)]
      omega
    omega
  have hsh160_lt : p1'.toNat * 2 ^ 160 < 2 ^ 256 := by
    have : (2 ^ 96 : Nat) * 2 ^ 160 = 2 ^ 256 := by decide
    omega
  rw [Nat.mod_eq_of_lt hsh160_lt] at hsh160
  have ha_lt : (p0' >>> (Bytes.toU256 [96]).toNat).toNat < 2 ^ 160 := by
    rw [hsh96, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 96)]
    have := U256.toNat_lt p0'
    have : (2 ^ 160 : Nat) * 2 ^ 96 = 2 ^ 256 := by decide
    omega
  have hd_dvd : 2 ^ 160 ∣ (p1' <<< (Bytes.toU256 [160]).toNat).toNat := by
    rw [hsh160]
    exact dvd_mul_left _ _
  have h256 : (2 ^ 256 : Nat) = 2 ^ 160 * 2 ^ 96 := by decide
  rw [toNat_or_disjoint ha_lt hd_dvd, hsh96, hsh160]
  rw [q96W_toNat, show q96 = 2 ^ 96 from rfl] at hsub
  have hdvd96 : 2 ^ 96 ∣ p0'.toNat := by
    have hd1 : 2 ^ 96 ∣ p1'.toNat * 2 ^ 256 + p0'.toNat := by
      rw [hsub]; exact dvd_mul_right _ _
    have hd2 : 2 ^ 96 ∣ p1'.toNat * 2 ^ 256 := by
      rw [h256, ← Nat.mul_assoc]; exact dvd_mul_left _ _
    exact (Nat.dvd_add_right hd2).mp hd1
  obtain ⟨r, hr⟩ := hdvd96
  have h256' : p1'.toNat * 2 ^ 256 = (p1'.toNat * 2 ^ 160) * 2 ^ 96 := by
    rw [h256, Nat.mul_assoc]
  rw [h256', hr, Nat.mul_comm (2 ^ 96) r, ← Nat.add_mul, Nat.mul_comm (2 ^ 96) _] at hsub
  change p0'.toNat / 2 ^ 96 + p1'.toNat * 2 ^ 160 = _
  rw [hr, Nat.mul_div_cancel_left r (Nat.two_pow_pos 96), show q96 = 2 ^ 96 from rfl, Nat.add_comm]
  exact Nat.mul_right_cancel (Nat.two_pow_pos 96) hsub

theorem c201_spec : c201Spec := by
  intro nd endN P x y retA rest mem _ hs hst hm
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5810_c201] at hs
  step_cps_all
  refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
  rw [maxU256_def] at hst
  step_cps_all
  rw [q96W_def] at hst
  try norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have hlt : x.toNat * y.toNat / 2 ^ 256 < 2 ^ 96 := by
      have hgt0 := U256.eqCheck_eq_zero_iff.mp hz
      have := U256.gtCheck_ne_zero_iff.mp hgt0
      rw [U256.lt_iff_toNat_lt_toNat, mul512_hi, q96W_toNat, show q96 = 2 ^ 96 from rfl] at this
      exact this
    dsimp only [t_585b_c201] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_5860_c201] at hs
      step_cps_all
      refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
      rw [q96W_def] at hst
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      have hfit : x.toNat * y.toNat / q96 < 2 ^ 256 := by
        rw [Nat.div_lt_iff_lt_mul (by unfold q96; omega), Nat.mul_comm (2 ^ 256) q96]
        rw [show q96 = 2 ^ 96 from rfl]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 256)).mp hlt
      rw [Blanc.CL.FullMath.mulDiv_of_cond (by unfold q96; omega) hfit]
      exact congrArg some (mulDiv_q96_formula x y hlt).symm
    · intro nx hzf hs hc hst hm
      dsimp only [t_5881_c201] at hs
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      have hf := mulDiv_fast_of_p1_zero q96W_ne_zero hzf
      rw [q96W_toNat] at hf
      have hdiv : ((x * y) >>> (Bytes.toU256 [96]).toNat).toNat = (x * y / q96W).toNat := by
        rw [U256.toNat_shiftRight, show (Bytes.toU256 [96]).toNat = 96 by decide,
          Nat.shiftRight_eq_div_pow, U256.toNat_div q96W_ne_zero, q96W_toNat, show q96 = 2 ^ 96 from rfl]
      rw [hdiv]
      exact hf
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

/-! ### `c179` & `c180`: `SqrtPriceMath.getAmount1Delta` -/

theorem c179_spec : c179Spec := by
  intro nd endN P a b L retA rest mem hclean hs hst hm
  rcases hclean with ⟨ha, hb, hL⟩
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_59e2_c179] at hs
  step_cps_all
  try norm_stack hst
  rw [q96W_def, and_mask128_of_lt hL, and_mask160_of_lt ha, and_mask160_of_lt hb] at hst
  refine cps_callNext hs hc hst hm
    (fun nx g endK hg hs' _ hst' hm' => by
      rw [show cert.prog[201]? = some t_5810_c201 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c201_spec nx endK P _ _ _ _ mem trivial hs' hst' hm')
    fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
  obtain ⟨r, hr, hst2, hm2⟩ := hq
  have hs := hs2
  dsimp only [t_5a34_c179] at hs
  have hc := hmctx
  have hst := hst2
  have hm := hm2
  step_cps_all
  refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
  step_cps_all
  try norm_stack hst
  apply cps_ret hs hst hm
  intro mid' _ _ hst' hm'
  refine ⟨_, ?_, hst', hm'⟩
  dsimp only
  rw [toNat_absDiff_word ha hb] at hr
  unfold getAmount1Delta
  rw [hr]
  dsimp only [Option.map_some, Option.some.injEq]
  have hmm : (U256.mulmod L (((a - b).arithmeticShiftRight (Bytes.toU256 [255]).toNat + (a - b)).xor
      ((a - b).arithmeticShiftRight (Bytes.toU256 [255]).toNat)) q96W).toNat =
      L.toNat * absDiff a.toNat b.toNat % q96 := by
    rw [U256.toNat_mulmod q96W_ne_zero, q96W_toNat, toNat_absDiff_word ha hb]
  have hmm_ne_zero_iff :
      ((((U256.mulmod L (((a - b).arithmeticShiftRight (Bytes.toU256 [255]).toNat + (a - b)).xor
          ((a - b).arithmeticShiftRight (Bytes.toU256 [255]).toNat)) q96W).eqCheck 0).eqCheck 0).and
        (Bytes.toU256 [1])).toNat = if 0 < L.toNat * absDiff a.toNat b.toNat % q96 then 1 else 0 := by
    set mm := U256.mulmod L (((a - b).arithmeticShiftRight (Bytes.toU256 [255]).toNat + (a - b)).xor
      ((a - b).arithmeticShiftRight (Bytes.toU256 [255]).toNat)) q96W
    by_cases hz : L.toNat * absDiff a.toNat b.toNat % q96 = 0
    · have hmm0 : mm = 0 := U256.toNat_inj _ _ (by rw [hmm, hz]; rfl)
      rw [hmm0, ite_eq_right (by omega)]
      decide
    · have hmm0 : mm ≠ 0 := fun h => hz (by rw [← hmm, h]; rfl)
      have heq0 : mm.eqCheck 0 = 0 := U256.eqCheck_eq_zero_iff.mpr hmm0
      rw [heq0, ite_eq_left (by omega)]
      decide
  unfold Blanc.CL.addW
  rw [toNat_add_lt, hmm_ne_zero_iff]
  simp only [gt_iff_lt, and_true, Nat.add_comm _ r.toNat]

theorem c180_spec : c180Spec := by
  intro nd endN P a b L retA rest mem hclean hs hst hm
  rcases hclean with ⟨ha, hb, hL⟩
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5a3d_c180] at hs
  step_cps_all
  try norm_stack hst
  rw [and_mask128_of_lt hL, and_mask160_of_lt ha, and_mask160_of_lt hb] at hst
  refine cps_callNext hs hc hst hm
    (fun nx g endK hg hs' _ hst' hm' => by
      rw [show cert.prog[201]? = some t_5810_c201 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c201_spec nx endK P _ _ _ _ mem trivial hs' hst' hm')
    fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
  obtain ⟨r, hr, hst2, hm2⟩ := hq
  have hs := hs2
  dsimp only [t_364f_c180] at hs
  have hc := hmctx
  have hst := hst2
  have hm := hm2
  step_cps_all
  try norm_stack hst
  apply cps_ret hs hst hm
  intro mid' _ _ hst' hm'
  refine ⟨r, ?_, hst', hm'⟩
  dsimp only
  rw [toNat_absDiff_word ha hb] at hr
  unfold getAmount1Delta Blanc.CL.addW
  rw [hr]
  simp only [Option.map_some, Bool.false_eq_true, and_false, ite_false, Nat.add_zero,
    Nat.mod_eq_of_lt (U256.toNat_lt r)]

/-! ### `c178` & `c181`: `SqrtPriceMath.getAmount0Delta` via `c118` and `c120` -/

private theorem c118_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {A B L retA : U256} {rest : List U256} {mem : Memory}
    (hle : A.toNat ≤ B.toNat) (hclean : PricesClean A B L)
    (hs : SFunc.RunSpine cert nd t_5ab2_c118 endN) (hst : nd.start.state.stack = B :: A :: L :: retA :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P (fun mid => ∃ r,
      getAmount0Delta A.toNat B.toNat L.toNat true = some r.toNat ∧
      mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem) nd endN := by
  rcases hclean with ⟨hA, hB, hL⟩
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5ab2_c118] at hs
  step_cps_all
  rw [and_mask160_of_lt hA] at hst
  try norm_stack hst
  apply cps_branchTo hs hc hst hm
  · intro nx hA0 hs hc hst hm
    have hAne : A ≠ 0 := U256.eqCheck_eq_zero_iff.mp hA0
    have hA_pos : 0 < A.toNat := U256.toNat_pos hAne
    have hB_pos : 0 < B.toNat := Nat.lt_of_lt_of_le hA_pos hle
    have hBne : B ≠ 0 := fun h => by rw [h, show (0 : U256).toNat = 0 from rfl] at hB_pos; omega
    dsimp only [t_5ad1_c118] at hs
    step_cps_all
    rw [mask128Shl96W_def, and_mask128Shl96 hL, and_mask160_of_lt hB] at hst
    try norm_stack hst
    refine cps_callNext hs hc hst hm
      (fun nx g endK hg hs' _ hst' hm' => by
        rw [show cert.prog[182]? = some t_5c68_c182 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c182_spec nx endK P _ _ _ _ _ mem trivial hs' hst' hm')
      fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨r, hr, hst2, hm2⟩ := hq
    have hs := hs2
    dsimp only [t_5b16_c118] at hs
    have hc := hmctx
    have hst := hst2
    have hm := hm2
    step_cps_all
    try norm_stack hst
    apply cps_ret hs hst hm
    intro mid' _ _ hst' hm'
    refine ⟨_, ?_, hst', hm'⟩
    have hmul := toNat_mul_q96 hL
    have hsub := toNat_sub_of_le hle
    rw [hmul, and_mask160_of_lt (by rw [hsub]; omega), hsub] at hr
    have hqlt : r.toNat ≤ 2 ^ 224 := by
      have h1 := Blanc.CL.FullMath.mulDivRoundingUp_eq_some hr
      have h2 := amount0_quot_lt (A := A.toNat) (B := B.toNat) hL
      rw [h1, ceilDiv]
      split <;> omega
    have hdiv_fit : r.toNat / A.toNat + 1 < 2 ^ 256 := by
      have := Nat.div_le_self r.toNat A.toNat
      have : (2 ^ 224 : Nat) + 1 < 2 ^ 256 := by decide
      omega
    rw [toNat_divRoundingUp_word_comm hAne hdiv_fit]
    have hmin : min A.toNat B.toNat = A.toNat := Nat.min_eq_left hle
    have hmax : max A.toNat B.toNat = B.toNat := Nat.max_eq_right hle
    rw [getAmount0Delta_up_eq hL (by rw [hmin]; exact hA_pos), hmin, hmax]
    unfold amount0Ceil
    rw [← Blanc.CL.UnsafeMath.divRoundingUp_eq_ceilDiv (Nat.ne_of_gt hA_pos),
      ← Blanc.CL.FullMath.mulDivRoundingUp_eq_some hr]
  · intro nx g _ hg hs _ _ _
    rw [show cert.prog[119]? = some t_5b22_c119 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem c178_spec : c178Spec := by
  intro nd endN P a b L retA rest mem hclean hs hst hm
  rcases hclean with ⟨ha, hb, hL⟩
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5a7d_c178] at hs
  step_cps_all
  rw [and_mask160_of_lt ha, and_mask160_of_lt hb] at hst
  try norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx hz hs _ hst hm
    have hle : a.toNat ≤ b.toNat := by
      have := U256.gtCheck_eq_zero_iff.mp hz
      rw [U256.lt_iff_toNat_lt_toNat] at this
      omega
    exact c118_spec hle ⟨ha, hb, hL⟩ hs hst hm
  · intro nx hnz hs hc hst hm
    have hlt : b.toNat < a.toNat := by
      have := U256.gtCheck_ne_zero_iff.mp hnz
      rw [U256.lt_iff_toNat_lt_toNat] at this
      exact this
    dsimp only [t_5b2e_c178] at hs
    step_cps_all
    apply cps_jump hs hc hst hm
    intro nx g hg hs _ hst hm
    rw [show cert.prog[118]? = some t_5ab2_c118 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    norm_stack hst
    have hsymm : getAmount0Delta a.toNat b.toNat L.toNat true =
        getAmount0Delta b.toNat a.toNat L.toNat true := by
      unfold getAmount0Delta
      rw [Nat.min_comm a.toNat b.toNat, Nat.max_comm a.toNat b.toNat]
    dsimp only
    rw [hsymm]
    exact c118_spec (Nat.le_of_lt hlt) ⟨hb, ha, hL⟩ hs hst hm

private theorem c120_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {A B L retA : U256} {rest : List U256} {mem : Memory}
    (hle : A.toNat ≤ B.toNat) (hclean : PricesClean A B L)
    (hs : SFunc.RunSpine cert nd t_5b68_c120 endN) (hst : nd.start.state.stack = A :: B :: L :: retA :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P (fun mid => ∃ r,
      getAmount0Delta A.toNat B.toNat L.toNat false = some r.toNat ∧
      mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem) nd endN := by
  rcases hclean with ⟨hA, hB, hL⟩
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5b68_c120] at hs
  step_cps_all
  rw [and_mask160_of_lt hA] at hst
  try norm_stack hst
  apply cps_branchTo hs hc hst hm
  · intro nx hA0 hs hc hst hm
    have hAne : A ≠ 0 := U256.eqCheck_eq_zero_iff.mp hA0
    have hA_pos : 0 < A.toNat := U256.toNat_pos hAne
    have hB_pos : 0 < B.toNat := Nat.lt_of_lt_of_le hA_pos hle
    dsimp only [t_5b87_c120] at hs
    step_cps_all
    rw [mask128Shl96W_def, and_mask128Shl96 hL, and_mask160_of_lt hB] at hst
    try norm_stack hst
    refine cps_callNext hs hc hst hm
      (fun nx g endK hg hs' _ hst' hm' => by
        rw [show cert.prog[191]? = some t_5943_c191 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c191_spec nx endK P _ _ _ _ _ mem trivial hs' hst' hm')
      fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨r, hr, hst2, hm2⟩ := hq
    have hs := hs2
    dsimp only [t_5bd0_c120] at hs
    have hc := hmctx
    have hst := hst2
    have hm := hm2
    step_cps_all
    refine cps_callNext hs hc hst hm
      (fun nx g endK hg hs' _ hst' hm' => by
        rw [show cert.prog[184]? = some t_4922_c184 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c184_rule nx endK P _ _ _ _ mem trivial hs' hst' hm')
      fun nx mid2 e2 he2 _ _ _ _ hmctx2 hq2 hs3 => ?_
    obtain ⟨r2, hr2, hst3, hm3⟩ := hq2
    have hs := hs3
    dsimp only [t_364f_c120] at hs
    have hc := hmctx2
    have hst := hst3
    have hm := hm3
    step_cps_all
    apply cps_ret hs hst hm
    intro mid' _ _ hst' hm'
    refine ⟨r2, ?_, hst', hm'⟩
    have hmul := toNat_mul_q96 hL
    have hsub := toNat_sub_of_le hle
    rw [hmul, and_mask160_of_lt (by rw [hsub]; omega), hsub] at hr
    have hA_ne : A.toNat ≠ 0 := Nat.ne_of_gt hA_pos
    have hr2_eq : r2.toNat = r.toNat / A.toNat := by
      unfold Blanc.CL.solDiv at hr2
      rw [ite_eq_right hA_ne, Option.some.injEq] at hr2
      exact hr2.symm
    have hr_eq : r.toNat = L.toNat * 2 ^ 96 * (B.toNat - A.toNat) / B.toNat :=
      Blanc.CL.FullMath.mulDiv_eq_some hr
    have hmin : min A.toNat B.toNat = A.toNat := Nat.min_eq_left hle
    have hmax : max A.toNat B.toNat = B.toNat := Nat.max_eq_right hle
    rw [getAmount0Delta_down_eq hL (by rw [hmin]; exact hA_pos), hmin, hmax]
    unfold amount0Floor
    rw [hr2_eq, hr_eq, Nat.div_div_eq_div_mul]
  · intro nx g _ hg hs _ _ _
    rw [show cert.prog[119]? = some t_5b22_c119 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem c181_spec : c181Spec := by
  intro nd endN P a b L retA rest mem hclean hs hst hm
  rcases hclean with ⟨ha, hb, hL⟩
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5b34_c181] at hs
  step_cps_all
  rw [and_mask160_of_lt ha, and_mask160_of_lt hb] at hst
  apply cps_branch hs hc hst hm
  · intro nx hz hs _ hst hm
    have hle : a.toNat ≤ b.toNat := by
      have := U256.gtCheck_eq_zero_iff.mp hz
      rw [U256.lt_iff_toNat_lt_toNat] at this
      omega
    dsimp only
    exact c120_spec hle ⟨ha, hb, hL⟩ hs hst hm
  · intro nx hnz hs hc hst hm
    have hlt : b.toNat < a.toNat := by
      have := U256.gtCheck_ne_zero_iff.mp hnz
      rw [U256.lt_iff_toNat_lt_toNat] at this
      exact this
    dsimp only [t_5bd5_c181] at hs
    step_cps_all
    apply cps_jump hs hc hst hm
    intro nx g hg hs _ hst hm
    rw [show cert.prog[120]? = some t_5b68_c120 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    norm_stack hst
    have hsymm : getAmount0Delta a.toNat b.toNat L.toNat false =
        getAmount0Delta b.toNat a.toNat L.toNat false := by
      unfold getAmount0Delta
      rw [Nat.min_comm a.toNat b.toNat, Nat.max_comm a.toNat b.toNat]
    dsimp only
    rw [hsymm]
    exact c120_spec (Nat.le_of_lt hlt) ⟨hb, ha, hL⟩ hs hst hm

/-! ### `c183` & `c192`: `SqrtPriceMath.getNextSqrtPriceFromAmount0RoundingUp` via `c121` -/

private theorem c121_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {top p L amt retA : U256} {rest : List U256} {mem : Memory}
    (hL : L.toNat < 2 ^ 128) (hamt : amt ≠ 0)
    (hs : SFunc.RunSpine cert nd t_5d5d_c121 endN)
    (hst : nd.start.state.stack = top :: p :: amt :: (L * q96W) :: mask160W :: retA :: rest)
    (hm : nd.start.state.memory.ByteEq mem) :
    SpineSeg P (fun mid => ∃ r,
      (match Blanc.CL.solDiv (L.toNat * 2 ^ 96) p.toNat with
      | none => none
      | some q => match Blanc.CL.checkedAddW q amt.toNat with
        | none => none
        | some den => some (Blanc.CL.UnsafeMath.divRoundingUp (L.toNat * 2 ^ 96) den % 2 ^ 160)) =
        some r.toNat ∧
      mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem) nd endN := by
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5d5d_c121] at hs
  step_cps_all
  try norm_stack hst
  refine cps_callNext hs hc hst hm
    (fun nx g endK hg hs' _ hst' hm' => by
      rw [show cert.prog[184]? = some t_4922_c184 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c184_rule nx endK P _ _ _ _ mem trivial hs' hst' hm')
    fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
  obtain ⟨q, hq, hst2, hm2⟩ := hq
  have hs := hs2
  dsimp only [t_5d6c_c121] at hs
  have hc := hmctx
  have hst := hst2
  have hm := hm2
  step_cps_all
  refine cps_callNext hs hc hst hm
    (fun nx g endK hg hs' _ hst' hm' => by
      rw [show cert.prog[124]? = some t_2ffa_c124 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      exact c124_rule nx endK P _ _ _ _ mem trivial hs' hst' hm')
    fun nx mid2 e2 he2 _ _ _ _ hmctx2 hq2 hs3 => ?_
  obtain ⟨den, hden, hst3, hm3⟩ := hq2
  have hs := hs3
  dsimp only [t_5d71_c121] at hs
  have hc := hmctx2
  have hst := hst3
  have hm := hm3
  step_cps_all
  try norm_stack hst
  apply cps_ret hs hst hm
  intro mid' _ _ hst' hm'
  refine ⟨_, ?_, hst', hm'⟩
  have hmul := toNat_mul_q96 hL
  rw [hmul] at hq
  have hden_pos : 0 < den.toNat := by
    unfold Blanc.CL.checkedAddW at hden
    split at hden
    · simp only [Option.some.injEq] at hden
      have hamt_pos := U256.toNat_pos hamt
      omega
    · simp only [reduceCtorEq] at hden
  have hden_ne : den ≠ 0 := fun h => by rw [h, show (0 : U256).toNat = 0 from rfl] at hden_pos; omega
  have hlt_fit : (L * q96W).toNat / den.toNat + 1 < 2 ^ 256 := by
    rw [hmul]
    have := Nat.div_le_self (L.toNat * 2 ^ 96) den.toNat
    have : (2 ^ 128 : Nat) * 2 ^ 96 = 2 ^ 224 := by decide
    have : (2 ^ 224 : Nat) + 1 < 2 ^ 256 := by decide
    omega
  rw [toNat_and_mask160, toNat_divRoundingUp_word_comm hden_ne hlt_fit, hmul, hq]
  dsimp only
  rw [hden]

theorem c183_spec : c183Spec := by
  intro nd endN P p L amt retA rest mem hclean hs hst hm
  rcases hclean with ⟨hp, hL⟩
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5d07_c183] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hamt0 hs hc hst hm
    have hamt : amt ≠ 0 := U256.eqCheck_eq_zero_iff.mp hamt0
    have hamt_nat : amt.toNat ≠ 0 := fun h => hamt (U256.toNat_inj _ _ (by rw [h]; rfl))
    dsimp only [t_5d10_c183] at hs
    step_cps_all
    rw [mask128Shl96W_def, and_mask128Shl96 hL, and_mask160_of_lt hp] at hst
    try norm_stack hst
    refine cps_callNext hs hc hst hm
      (fun nx g endK hg hs' _ hst' hm' => by
        rw [show cert.prog[184]? = some t_4922_c184 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        exact c184_rule nx endK P _ _ _ _ mem trivial hs' hst' hm')
      fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨q, hq, hst2, hm2⟩ := hq
    have hq_eq : q.toNat = (amt * p).toNat / amt.toNat := by
      unfold Blanc.CL.solDiv at hq
      rw [ite_eq_right hamt_nat, Option.some.injEq] at hq
      exact hq.symm
    have hs := hs2
    dsimp only [t_5d57_c183] at hs
    have hc := hmctx
    have hst := hst2
    have hm := hm2
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx hqp hs hc hst hm
      have hne : q ≠ p := U256.eqCheck_eq_zero_iff.mp hqp
      have hne_nat : Blanc.CL.mulW amt.toNat p.toNat / amt.toNat ≠ p.toNat := by
        intro h
        apply hne
        apply U256.toNat_inj
        rw [hq_eq, ← h, U256.toNat_mul, Nat.lowBits_eq]
        rfl
      dsimp only
      unfold getNextSqrtPriceFromAmount0RoundingUp
      rw [ite_eq_right hamt_nat, ite_eq_left rfl, ite_eq_right (fun h => hne_nat h.1)]
      exact c121_spec hL hamt hs hst hm
    · intro nx hqp hs hc hst hm
      have hqp_eq : q = p := by
        by_contra h
        exact hqp (U256.eqCheck_eq_zero_iff.mpr h)
      have hprod_div : Blanc.CL.mulW amt.toNat p.toNat / amt.toNat = p.toNat := by
        unfold Blanc.CL.mulW
        rw [← Nat.lowBits_eq, ← U256.toNat_mul, ← hq_eq, hqp_eq]
      dsimp only [t_5d7d_c183] at hs
      step_cps_all
      apply cps_branchTo hs hc hst hm
      · intro nx hnowrap hs hc hst hm
        have hle_sum : (L * q96W).toNat ≤ (L * q96W + amt * p).toNat := by
          have := U256.ltCheck_eq_zero_iff.mp hnowrap
          rw [U256.lt_iff_toNat_lt_toNat] at this
          omega
        have hmul_num := toNat_mul_q96 hL
        have haddw : Blanc.CL.addW (L.toNat * 2 ^ 96) (Blanc.CL.mulW amt.toNat p.toNat) =
            (L * q96W + amt * p).toNat := by
          unfold Blanc.CL.addW Blanc.CL.mulW
          rw [toNat_add_lt, hmul_num, U256.toNat_mul, Nat.lowBits_eq]
        have hle_fast : L.toNat * 2 ^ 96 ≤ Blanc.CL.addW (L.toNat * 2 ^ 96) (Blanc.CL.mulW amt.toNat p.toNat) := by
          rw [haddw, ← hmul_num]; exact hle_sum
        dsimp only [t_5d87_c183] at hs
        step_cps_all
        refine cps_callNext hs hc hst hm
          (fun nx g endK hg hs' _ hst' hm' => by
            rw [show cert.prog[182]? = some t_5c68_c182 from rfl] at hg
            obtain ⟨rfl⟩ := Option.some.inj hg
            exact c182_spec nx endK P _ _ _ _ _ mem trivial hs' hst' hm')
          fun nx mid2 e2 he2 _ _ _ _ hmctx2 hq2 hs3 => ?_
        obtain ⟨r, hr, hst3, hm3⟩ := hq2
        have hs := hs3
        dsimp only [t_5d91_c183] at hs
        have hc := hmctx2
        have hst := hst3
        have hm := hm3
        step_cps_all
        try norm_stack hst
        apply cps_ret hs hst hm
        intro mid' _ _ hst' hm'
        refine ⟨_, ?_, hst', hm'⟩
        dsimp only
        rw [hmul_num, ← haddw] at hr
        unfold getNextSqrtPriceFromAmount0RoundingUp
        rw [ite_eq_right hamt_nat, ite_eq_left rfl, ite_eq_left ⟨hprod_div, hle_fast⟩, hr]
        simp only [Option.map_some, toNat_and_mask160]
      · intro nx g hwrap hg hs _ hst hm
        have hmul_num := toNat_mul_q96 hL
        have hlt_sum : (L * q96W + amt * p).toNat < (L * q96W).toNat := by
          have := U256.ltCheck_ne_zero_iff.mp hwrap
          rw [U256.lt_iff_toNat_lt_toNat] at this
          exact this
        have hnot_le : ¬ (L.toNat * 2 ^ 96 ≤ Blanc.CL.addW (L.toNat * 2 ^ 96) (Blanc.CL.mulW amt.toNat p.toNat)) := by
          unfold Blanc.CL.addW Blanc.CL.mulW
          rw [toNat_add_lt, hmul_num, U256.toNat_mul, Nat.lowBits_eq] at hlt_sum
          omega
        rw [show cert.prog[121]? = some t_5d5d_c121 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        dsimp only
        unfold getNextSqrtPriceFromAmount0RoundingUp
        rw [ite_eq_right hamt_nat, ite_eq_left rfl, ite_eq_right (fun h => hnot_le h.2)]
        exact c121_spec hL hamt hs hst hm
  · intro nx hamt0 hs hc hst hm
    have hamt_eq : amt = 0 := by
      by_contra h
      exact hamt0 (U256.eqCheck_eq_zero_iff.mpr h)
    have hamt_nat : amt.toNat = 0 := by rw [hamt_eq]; rfl
    dsimp only [t_5d95_c183] at hs
    step_cps_all
    try norm_stack hst
    apply cps_ret hs hst hm
    intro mid' _ _ hst' hm'
    refine ⟨p, ?_, hst', hm'⟩
    dsimp only
    unfold getNextSqrtPriceFromAmount0RoundingUp
    rw [ite_eq_left hamt_nat]

theorem c192_spec : c192Spec := by
  intro nd endN P p L amt retA rest mem hclean hs hst hm
  rcases hclean with ⟨hp, hL⟩
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5c91_c192] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hamt0 hs hc hst hm
    have hamt : amt ≠ 0 := U256.eqCheck_eq_zero_iff.mp hamt0
    have hamt_nat : amt.toNat ≠ 0 := fun h => hamt (U256.toNat_inj _ _ (by rw [h]; rfl))
    dsimp only [t_5c9a_c192] at hs
    step_cps_all
    rw [mask128Shl96W_def, and_mask128Shl96 hL, and_mask160_of_lt hp] at hst
    try norm_stack hst
    apply cps_branch hs hc hst hm
    · intro nx hcond hs hc hst hm
      have hcond1 : (amt * p / amt).eqCheck p ≠ 0 ∧ (L * q96W).gtCheck (amt * p) ≠ 0 := by
        have hnz := U256.eqCheck_eq_zero_iff.mp hcond
        by_contra h
        apply hnz
        by_cases h1 : (amt * p / amt).eqCheck p = 0
        · rw [h1, show U256.and 0 ((L * q96W).gtCheck (amt * p)) = 0 by
            apply U256.toNat_inj; rw [U256.toNat_and, show (0 : U256).toNat = 0 from rfl, Nat.zero_and]]
        · have h2 : (L * q96W).gtCheck (amt * p) = 0 := by
            by_contra hne; exact h ⟨h1, hne⟩
          rw [h2, show U256.and ((amt * p / amt).eqCheck p) 0 = 0 by
            apply U256.toNat_inj; rw [U256.toNat_and, show (0 : U256).toNat = 0 from rfl, Nat.and_zero]]
      have hdiv_eq : Blanc.CL.mulW amt.toNat p.toNat / amt.toNat = p.toNat := by
        have heq := U256.eqCheck_ne_zero_iff.mp hcond1.1
        unfold Blanc.CL.mulW
        rw [← Nat.lowBits_eq, ← U256.toNat_mul, ← U256.toNat_div hamt, heq]
      have hmul_num := toNat_mul_q96 hL
      have hlt_prod : Blanc.CL.mulW amt.toNat p.toNat < L.toNat * 2 ^ 96 := by
        have hgt := U256.gtCheck_ne_zero_iff.mp hcond1.2
        rw [U256.lt_iff_toNat_lt_toNat, hmul_num, U256.toNat_mul, Nat.lowBits_eq] at hgt
        exact hgt
      dsimp only [t_5ce6_c192] at hs
      step_cps_all
      try norm_stack hst
      refine cps_callNext hs hc hst hm
        (fun nx g endK hg hs' _ hst' hm' => by
          rw [show cert.prog[182]? = some t_5c68_c182 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c182_spec nx endK P _ _ _ _ _ mem trivial hs' hst' hm')
        fun nx mid e he _ _ _ _ hmctx hq hs2 => ?_
      obtain ⟨r, hr, hst2, hm2⟩ := hq
      have hs := hs2
      dsimp only [t_5030_c192] at hs
      have hc := hmctx
      have hst := hst2
      have hm := hm2
      step_cps_all
      refine cps_callNext hs hc hst hm
        (fun nx g endK hg hs' _ hst' hm' => by
          rw [show cert.prog[185]? = some t_5d9b_c185 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          exact c185_rule nx endK P _ _ _ mem trivial hs' hst' hm')
        fun nx mid2 e2 he2 _ _ _ _ hmctx2 hq2 hs3 => ?_
      obtain ⟨r2, hr2, hst3, hm3⟩ := hq2
      have hs := hs3
      dsimp only [t_364f_c192] at hs
      have hc := hmctx2
      have hst := hst3
      have hm := hm3
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid' _ _ hst' hm'
      refine ⟨r2, ?_, hst', hm'⟩
      dsimp only
      have hsub : (L * q96W - amt * p).toNat = L.toNat * 2 ^ 96 - Blanc.CL.mulW amt.toNat p.toNat := by
        unfold Blanc.CL.mulW
        have hlt_u : (amt * p).toNat < (L * q96W).toNat := by
          rw [hmul_num, U256.toNat_mul, Nat.lowBits_eq]
          exact hlt_prod
        rw [toNat_sub_of_le (Nat.le_of_lt hlt_u), hmul_num, U256.toNat_mul, Nat.lowBits_eq]
      rw [hmul_num, hsub] at hr
      unfold getNextSqrtPriceFromAmount0RoundingUp
      rw [ite_eq_right hamt_nat, ite_eq_right (by decide : ¬ (false = true)), ite_eq_left ⟨hdiv_eq, hlt_prod⟩, hr]
      exact hr2
    · intro nx _ hs _ _ _
      exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs
  · intro nx hamt0 hs hc hst hm
    have hamt_eq : amt = 0 := by
      by_contra h
      exact hamt0 (U256.eqCheck_eq_zero_iff.mpr h)
    have hamt_nat : amt.toNat = 0 := by rw [hamt_eq]; rfl
    dsimp only [t_5d02_c192] at hs
    step_cps_all
    try norm_stack hst
    apply cps_ret hs hst hm
    intro mid' _ _ hst' hm'
    refine ⟨p, ?_, hst', hm'⟩
    dsimp only
    unfold getNextSqrtPriceFromAmount0RoundingUp
    rw [ite_eq_left hamt_nat]

end Blanc.Lift.UniswapV4.PoolManager
