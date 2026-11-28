import Blanc.Lift.UniswapV4.PoolManager.SwapFullMath
import Blanc.Lift.UniswapV4.PoolManager.SwapSqrtPriceMath
import Blanc.Lift.UniswapV4.PoolManager.SwapTickMath

/-!
# `TickMath.getTickAtSqrtPrice` on the bytes (`c158`), and the full `IterRules` instance

Proves the tenth and final carried rule of `IterRules` (`c158Spec`, i.e.
`TickMath.getTickAtSqrtPrice` at `c158`) on the PoolManager bytecode certificate, and instantiates
`iterRules_instance : IterRules`:

* `c83_spec`: the fourteen squarings (`logLoopW`), scaling into `tickLow` and `tickHigh`, and
  candidate disambiguation with `c164` (`getSqrtPriceAtTick`);
* `c158_spec : c158Spec`: `TickMath.getTickAtSqrtPrice(uint160)` (`t_45fc_c158`), normalizing into
  Q64.64 via existing `c176_spec` (`BitMath.mostSignificantBit`) and handing off to `c83`;
* `iterRules_instance : IterRules`: all ten carried callee specifications of `swapIter_spec`
  discharged on the PoolManager bytecode.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL.TickMath (Word w msbW msbW_toNat logLoopW regW log2W minSqrtPrice maxSqrtPrice)

/-! ### `BitVec 256` / `U256` word bridges -/

private theorem encode_shiftLeft (x z : U256) :
    encode (x <<< z.toNat) = encode x <<< (encode z).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_shiftLeft, U256.toNat_shiftLeft, encode_toNat, encode_toNat]

private theorem and_ff_of_lt_256 {m : U256} (hm : m.toNat < 256) :
    U256.and m (Bytes.toU256 [255]) = m := by
  apply U256.toNat_inj
  rw [U256.toNat_and, show (Bytes.toU256 [255]).toNat = 2 ^ 8 - 1 by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hm]

private theorem shr127_shr128 (sq : Word) : (sq >>> 127) >>> 128 = sq >>> 255 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight,
    ← Nat.shiftRight_add]

private theorem logBit_eq (sq : Word) (k : Nat) (hk : 50 ≤ k) (hk' : k ≤ 63) :
    ((sq >>> 127) >>> 128) <<< k = (sq >>> (255 - k)) &&& w (2 ^ k) := by
  rw [shr127_shr128]
  apply BitVec.eq_of_toNat_eq
  have hsq : sq.toNat < 2 ^ 256 := sq.isLt
  have h256 : 2 ^ k < 2 ^ 256 := Nat.pow_lt_pow_right (by omega) (by omega)
  have hsub : 2 ^ 255 = 2 ^ k * 2 ^ (255 - k) := by rw [← Nat.pow_add, show k + (255 - k) = 255 by omega]
  have hsub2 : 2 ^ 256 = 2 ^ (k + 1) * 2 ^ (255 - k) := by
    rw [← Nat.pow_add, show k + 1 + (255 - k) = 256 by omega]
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ushiftRight,
    BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h256,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.and_two_pow]
  by_cases hhi : sq.toNat < 2 ^ 255
  · have htop : sq.toNat / 2 ^ 255 = 0 := Nat.div_eq_of_lt hhi
    have hq : sq.toNat / 2 ^ (255 - k) < 2 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hsub]; exact hhi
    have htb : (sq.toNat / 2 ^ (255 - k)).testBit k = false := Nat.testBit_lt_two_pow hq
    rw [htop, Nat.zero_mul, Nat.zero_mod, htb]
    rw [Bool.toNat_false, Nat.zero_mul]
  · have htop : sq.toNat / 2 ^ 255 = 1 := by
      have : sq.toNat < 2 * 2 ^ 255 := by omega
      exact (Nat.div_eq_iff (by positivity)).mpr ⟨by omega, by omega⟩
    have hq1 : 2 ^ k ≤ sq.toNat / 2 ^ (255 - k) := by
      rw [Nat.le_div_iff_mul_le (by positivity), ← hsub]; omega
    have hq2 : sq.toNat / 2 ^ (255 - k) < 2 ^ (k + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← hsub2]; exact hsq
    have htb : (sq.toNat / 2 ^ (255 - k)).testBit k = true := by
      have hd1 : 1 ≤ sq.toNat / 2 ^ (255 - k) / 2 ^ k := by
        rw [Nat.le_div_iff_mul_le (by positivity), Nat.one_mul]; exact hq1
      have hd2 : sq.toNat / 2 ^ (255 - k) / 2 ^ k < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm 2, ← Nat.pow_succ]; exact hq2
      have hd : sq.toNat / 2 ^ (255 - k) / 2 ^ k = 1 := by omega
      rw [Nat.testBit_eq_decide_div_mod_eq, hd]
      decide
    rw [htop, Nat.one_mul, Nat.mod_eq_of_lt h256, htb]
    rw [Bool.toNat_true, Nat.one_mul]

private def sqNext (r : Word) : Word :=
  let sq := r * r
  (sq >>> 127) >>> (sq >>> 255).toNat

private def sqBit (r : Word) (k : Nat) : Word :=
  ((r * r) >>> (255 - k)) &&& w (2 ^ k)

private theorem logLoopW_step (n : Nat) (hn : n < 14) (r l : Word) :
    logLoopW (n + 1) r l =
      logLoopW n (if n = 0 then (r * r) >>> 127 else sqNext r) (l ||| sqBit r (50 + n)) := by
  rcases n with _ | n
  · conv_lhs => unfold logLoopW
    unfold sqBit
    dsimp only
    rw [logBit_eq (r * r) 50 (by omega) (by omega), shr127_shr128, ite_eq_left rfl]
    rfl
  · conv_lhs => unfold logLoopW
    unfold sqNext sqBit
    dsimp only
    rw [logBit_eq (r * r) (50 + (n + 1)) (by omega) (by omega), shr127_shr128]

private theorem toInt_sx2_setWidth (x : U256) :
    (U256.signextend (Bytes.toU256 [2]) x).toInt = (BitVec.setWidth 24 (encode x)).toInt := by
  rw [toInt_sx2, BitVec.toInt_setWidth, encode_toNat, toInt_eq_encode, BitVec.toInt_eq_toNat_bmod,
    encode_toNat]
  exact Int.bmod_bmod_of_dvd (by decide)

/-! ### The fourteen squarings and candidate disambiguation (`c83`) -/

private theorem sqNext_of_words (r : U256) :
    encode (((r * r) >>> (Bytes.toU256 [0x7f]).toNat) >>>
        ((r * r) >>> (Bytes.toU256 [0xff]).toNat).toNat) =
      sqNext (encode r) := by
  unfold sqNext
  simp only [encode_shiftRight, encode_mul,
    show (encode (Bytes.toU256 [0x7f])).toNat = 127 by decide,
    show (encode (Bytes.toU256 [0xff])).toNat = 255 by decide]

private theorem sqBit_of_words (r : U256) (sB : Bytes) (k : Nat)
    (hsb : (Bytes.toU256 sB).toNat = 255 - k)
    (mB : Bytes) (hmb : encode (Bytes.toU256 mB) = w (2 ^ k)) :
    encode (U256.and (Bytes.toU256 mB) ((r * r) >>> (Bytes.toU256 sB).toNat)) =
      sqBit (encode r) k := by
  unfold sqBit
  rw [encode_and, BitVec.and_comm, hmb, encode_shiftRight, encode_mul, encode_toNat, hsb]

private theorem encode_log_words (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 msb : U256)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 m0 : U256)
    (hr1 : encode r1 = sqNext (encode r0)) (hr2 : encode r2 = sqNext (encode r1))
    (hr3 : encode r3 = sqNext (encode r2)) (hr4 : encode r4 = sqNext (encode r3))
    (hr5 : encode r5 = sqNext (encode r4)) (hr6 : encode r6 = sqNext (encode r5))
    (hr7 : encode r7 = sqNext (encode r6)) (hr8 : encode r8 = sqNext (encode r7))
    (hr9 : encode r9 = sqNext (encode r8)) (hr10 : encode r10 = sqNext (encode r9))
    (hr11 : encode r11 = sqNext (encode r10)) (hr12 : encode r12 = sqNext (encode r11))
    (hr13 : encode r13 = sqNext (encode r12)) (p : Nat)
    (hmsb : encode msb = msbW (w p <<< 32))
    (hr0 : encode r0 = regW (w p <<< 32) (encode msb))
    (hm0 : encode m0 = (msbW (w p <<< 32) - w 128) <<< 64)
    (hb13 : encode b13 = sqBit (encode r0) 63) (hb12 : encode b12 = sqBit (encode r1) 62)
    (hb11 : encode b11 = sqBit (encode r2) 61) (hb10 : encode b10 = sqBit (encode r3) 60)
    (hb9 : encode b9 = sqBit (encode r4) 59) (hb8 : encode b8 = sqBit (encode r5) 58)
    (hb7 : encode b7 = sqBit (encode r6) 57) (hb6 : encode b6 = sqBit (encode r7) 56)
    (hb5 : encode b5 = sqBit (encode r8) 55) (hb4 : encode b4 = sqBit (encode r9) 54)
    (hb3 : encode b3 = sqBit (encode r10) 53) (hb2 : encode b2 = sqBit (encode r11) 52)
    (hb1 : encode b1 = sqBit (encode r12) 51) (hb0 : encode b0 = sqBit (encode r13) 50) :
    encode ((((((((((((((m0.or b13).or b12).or b11).or b10).or b9).or b8).or b7).or b6).or b5).or
        b4).or b3).or b2).or b1).or b0) = log2W p := by
  simp only [encode_or, hm0, hb13, hb12, hb11, hb10, hb9, hb8, hb7, hb6, hb5, hb4, hb3, hb2, hb1,
    hb0]
  unfold log2W
  rw [← hmsb, ← hr0, hmsb]
  rw [logLoopW_step 13 (by omega), ite_eq_right (by omega), ← hr1]
  rw [logLoopW_step 12 (by omega), ite_eq_right (by omega), ← hr2]
  rw [logLoopW_step 11 (by omega), ite_eq_right (by omega), ← hr3]
  rw [logLoopW_step 10 (by omega), ite_eq_right (by omega), ← hr4]
  rw [logLoopW_step 9 (by omega), ite_eq_right (by omega), ← hr5]
  rw [logLoopW_step 8 (by omega), ite_eq_right (by omega), ← hr6]
  rw [logLoopW_step 7 (by omega), ite_eq_right (by omega), ← hr7]
  rw [logLoopW_step 6 (by omega), ite_eq_right (by omega), ← hr8]
  rw [logLoopW_step 5 (by omega), ite_eq_right (by omega), ← hr9]
  rw [logLoopW_step 4 (by omega), ite_eq_right (by omega), ← hr10]
  rw [logLoopW_step 3 (by omega), ite_eq_right (by omega), ← hr11]
  rw [logLoopW_step 2 (by omega), ite_eq_right (by omega), ← hr12]
  rw [logLoopW_step 1 (by omega), ite_eq_right (by omega), ← hr13]
  rw [logLoopW_step 0 (by omega), ite_eq_left rfl]
  unfold logLoopW
  rfl

private theorem c83_tail_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext} {p retAddr log2U : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd
      (.next (.push [0x36, 0x27, 0xa3, 0x01, 0xd7, 0x10, 0x55, 0x77, 0x4c, 0x85] (by decide))
      (.next (.plain .mul)
      (.next (.push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfd, 0x70, 0x9b, 0x7e,
        0x54, 0x80, 0xfb, 0xa5, 0xa5, 0x0f, 0xed, 0x5e, 0x62, 0xff, 0xc5, 0x56] (by decide))
      (.next (.plain (.dup 1)) (.next (.plain .add) (.next (.push [0x80] (by decide))
      (.next (.plain .sar) (.next (.push [0x02] (by decide)) (.next (.plain .signextend)
      (.next (.plain (.swap 0)) (.next (.push [0xdb, 0x2d, 0xf0, 0x9e, 0x81, 0x95, 0x9a, 0x81,
        0x45, 0x5e, 0x26, 0x07, 0x99, 0xa0, 0x63, 0x2f] (by decide))
      (.next (.plain .add) (.next (.push [0x80] (by decide)) (.next (.plain .sar)
      (.next (.push [0x02] (by decide)) (.next (.plain .signextend) (.next (.plain (.swap 1))
      (.next (.plain (.dup 2)) (.next (.plain (.dup 2)) (.next (.plain .eq)
      (.next (.push [] (by decide)) (.next (.plain .eq) (.next (.push [0x48, 0x91] (by decide))
      (.branch t_488c_c83 t_4891_c83)))))))))))))))))))))))) endN)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = log2U :: p :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hp1 : minSqrtPrice ≤ p.toNat) (hp2 : p.toNat < maxSqrtPrice)
    (hlog2 : encode log2U = log2W p.toNat) :
    SpineSeg P
      (fun mid => ∃ r : U256,
        Blanc.CL.TickMath.getTickAtSqrtPrice p.toNat = some ((r.toInt).bmod (2 ^ 24)) ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  iterate 2 step_cps
  generalize hls_eq : Bytes.toU256 [0x36, 0x27, 0xa3, 0x01, 0xd7, 0x10, 0x55, 0x77, 0x4c, 0x85] * log2U =
      lsU at hst
  have hls : encode lsU = log2W p.toNat * w 255738958999603826347141 := by
    rw [← hls_eq, encode_mul, hlog2, BitVec.mul_comm,
      show encode (Bytes.toU256 [0x36, 0x27, 0xa3, 0x01, 0xd7, 0x10, 0x55, 0x77, 0x4c, 0x85]) =
        w 255738958999603826347141 by decide]
  clear hls_eq hlog2
  step_cps_all
  norm_stack hst
  set loW := U256.signextend (Bytes.toU256 [0x02])
    ((lsU + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfd, 0x70, 0x9b, 0x7e,
      0x54, 0x80, 0xfb, 0xa5, 0xa5, 0x0f, 0xed, 0x5e, 0x62, 0xff, 0xc5, 0x56]).arithmeticShiftRight
      (Bytes.toU256 [0x80]).toNat)
  set hiW := U256.signextend (Bytes.toU256 [0x02])
    ((Bytes.toU256 [0xdb, 0x2d, 0xf0, 0x9e, 0x81, 0x95, 0x9a, 0x81,
      0x45, 0x5e, 0x26, 0x07, 0x99, 0xa0, 0x63, 0x2f] + lsU).arithmeticShiftRight
      (Bytes.toU256 [0x80]).toNat)
  have hp1' : 2 ^ 32 ≤ p.toNat := by unfold minSqrtPrice at hp1; omega
  have hp2' : p.toNat < 2 ^ 160 := by unfold maxSqrtPrice at hp2; omega
  have hlog_eq := Blanc.CL.TickMath.logWord_eq hp1' hp2'
  have hcands := Blanc.CL.TickMath.candidatesW_eq hp1' hp2'
  rw [← hlog_eq, ← hls] at hcands
  have hloI : loW.toInt = Blanc.CL.TickMath.tickLow p.toNat := by
    rw [show loW = _ from rfl, toInt_sx2_setWidth, encode_sar, encode_add,
      show (Bytes.toU256 [0x80]).toNat = 128 by decide,
      show encode (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfd, 0x70, 0x9b, 0x7e,
        0x54, 0x80, 0xfb, 0xa5, 0xa5, 0x0f, 0xed, 0x5e, 0x62, 0xff, 0xc5, 0x56]) =
        -w 3402992956809132418596140100660247210 by decide +kernel,
      ← BitVec.sub_eq_add_neg]
    exact hcands.1
  have hhiI : hiW.toInt = Blanc.CL.TickMath.tickHigh p.toNat := by
    rw [show hiW = _ from rfl, toInt_sx2_setWidth, encode_sar, encode_add, BitVec.add_comm,
      show (Bytes.toU256 [0x80]).toNat = 128 by decide,
      show encode (Bytes.toU256 [0xdb, 0x2d, 0xf0, 0x9e, 0x81, 0x95, 0x9a, 0x81,
        0x45, 0x5e, 0x26, 0x07, 0x99, 0xa0, 0x63, 0x2f]) =
        w 291339464771989622907027621153398088495 by decide]
    exact hcands.2
  have hlo_bmod : (loW.toInt).bmod (2 ^ 24) = loW.toInt := by
    rw [show loW = _ from rfl, toInt_sx2, Int.bmod_bmod_of_dvd (by decide)]
  have hhi_bmod : (hiW.toInt).bmod (2 ^ 24) = hiW.toInt := by
    rw [show hiW = _ from rfl, toInt_sx2, Int.bmod_bmod_of_dvd (by decide)]
  have htick_fn : Blanc.CL.TickMath.getTickAtSqrtPrice p.toNat =
      some (if Blanc.CL.TickMath.tickLow p.toNat = Blanc.CL.TickMath.tickHigh p.toNat
        then Blanc.CL.TickMath.tickLow p.toNat
        else if Blanc.CL.TickMath.sqrtPriceAtTick (Blanc.CL.TickMath.tickHigh p.toNat) ≤ p.toNat
          then Blanc.CL.TickMath.tickHigh p.toNat else Blanc.CL.TickMath.tickLow p.toNat) := by
    unfold Blanc.CL.TickMath.getTickAtSqrtPrice Blanc.CL.TickMath.tickAtSqrtPrice
    rw [ite_eq_left ⟨hp1, hp2⟩]
  rw [show (Bytes.toU256 []).eqCheck (loW.eqCheck hiW) = U256.eqCheck 0 (loW.eqCheck hiW) from rfl]
    at hst
  apply cps_branch hs hc hst hm
  · intro nx hzeq hs hc hst hm
    have heq_w : loW = hiW := by
      have hne0 : loW.eqCheck hiW ≠ 0 := by
        intro h0
        rw [h0] at hzeq
        exact (by decide : U256.eqCheck 0 0 ≠ 0) hzeq
      by_contra hne
      exact hne0 (by unfold U256.eqCheck; rw [ite_eq_right hne])
    have heq_t : Blanc.CL.TickMath.tickLow p.toNat = Blanc.CL.TickMath.tickHigh p.toNat := by
      rw [← hloI, ← hhiI, heq_w]
    dsimp only [t_488c_c83] at hs
    step_cps_all
    norm_stack hst
    apply cps_ret hs hst hm
    intro mid _ _ hst' hm'
    refine ⟨loW, ?_, hst', hm'⟩
    rw [htick_fn, ite_eq_left heq_t, hlo_bmod, hloI]
  · intro nx hzne hs hc hst hm
    have hne_w : loW ≠ hiW := by
      intro h0
      apply hzne
      rw [h0, show hiW.eqCheck hiW = 1 by unfold U256.eqCheck; rw [ite_eq_left rfl]]
      decide
    have hne_t : Blanc.CL.TickMath.tickLow p.toNat ≠ Blanc.CL.TickMath.tickHigh p.toNat := by
      intro h0
      exact hne_w (U256.toInt_inj (by rw [hloI, hhiI, h0]))
    dsimp only [t_4891_c83] at hs
    step_cps_all
    have hp_mask : U256.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) p = p :=
      Eq.trans (U256.and_comm (x := mask160W) (y := p)) (and_mask160_of_lt hp2')
    rw [hp_mask] at hst
    refine cps_callNext hs hc hst hm
      (fun nx' g' endK hg' hs' _ hst' hm' => by
        rw [show cert.prog[164]? = some t_4158_c164 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c164_spec hs' rfl hst' hm')
      fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨s, hs_eq, hst', hm'⟩ := hq
    obtain ⟨hr1, hr2⟩ := Blanc.CL.TickMath.tickHigh_range hp1 hp2
    have hs_val : s.toNat = Blanc.CL.TickMath.sqrtPriceAtTick (Blanc.CL.TickMath.tickHigh p.toNat) := by
      rw [hhi_bmod, hhiI, Blanc.CL.TickMath.getSqrtPriceAtTick_some hr1 hr2, Option.some.injEq] at hs_eq
      exact hs_eq.symm
    have hs_lt : s.toNat < 2 ^ 160 := by
      rw [hs_val]
      exact Blanc.CL.TickMath.sqrtPriceAtTick_lt_two_pow_160 hr1 hr2
    have hs_mask : s.and (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) = s :=
      and_mask160_of_lt hs_lt
    have hs := hs2
    have hc := hmctx
    have hst := hst'
    have hm := hm'
    dsimp only [t_48c5_c83] at hs
    step_cps_all
    rw [hs_mask] at hst
    apply cps_branch hs hc hst hm
    · intro nx hle hs hc hst hm
      have hsp : Blanc.CL.TickMath.sqrtPriceAtTick (Blanc.CL.TickMath.tickHigh p.toNat) ≤ p.toNat := by
        rw [← hs_val]
        have hnot := U256.not_lt_of_ltCheck_eq_zero (x := p) (y := s) hle
        rw [U256.lt_iff_toNat_lt_toNat] at hnot
        omega
      dsimp only [t_48cc_c83] at hs
      step_cps_all
      norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨hiW, ?_, hst', hm'⟩
      rw [htick_fn, ite_eq_right hne_t, ite_eq_left hsp, hhi_bmod, hhiI]
    · intro nx hgt hs hc hst hm
      have hsp : ¬ Blanc.CL.TickMath.sqrtPriceAtTick (Blanc.CL.TickMath.tickHigh p.toNat) ≤ p.toNat := by
        rw [← hs_val]
        have hlt : p < s := by
          by_contra hnot
          exact hgt (U256.gtCheck_eq_zero_iff.mpr hnot)
        rw [U256.lt_iff_toNat_lt_toNat] at hlt
        omega
      dsimp only [t_48cf_c83] at hs
      step_cps_all
      norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨loW, ?_, hst', hm'⟩
      rw [htick_fn, ite_eq_right hne_t, ite_eq_right hsp, hlo_bmod, hloI]

private theorem sqBlockA_cps {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {f : SFunc} {r : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd (.next (.plain (.dup 0)) (.next (.plain .mul)
      (.next (.plain (.dup 0)) (.next (.push [0x7f] (by decide)) (.next (.plain .shr)
      (.next (.plain (.dup 1)) (.next (.push [0xff] (by decide)) (.next (.plain .shr)
      (.next (.plain .shr) f))))))))) endN)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = r :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (k : ∀ (nx : Frame.Run.Node) (r' : U256),
      encode r' = sqNext (encode r) →
      SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = r' :: (r * r) :: rest →
      nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  step_cps_all
  generalize hr_eq : (((r * r) >>> (Bytes.toU256 [0x7f]).toNat) >>>
      ((r * r) >>> (Bytes.toU256 [0xff]).toNat).toNat) = r' at hst
  exact k _ r' (by rw [← hr_eq]; exact sqNext_of_words r) hs hc hst hm

private theorem c83_phase2_cps {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {f : SFunc}
    {r0 r1 r2 r3 r4 r5 r6 msb p retAddr : U256} {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd
      (.next (.plain (.dup 0)) (.next (.plain .mul) (.next (.plain (.swap 0)) (.next (.plain (.dup 1))
      (.next (.push [0x7f] (by decide)) (.next (.plain .shr) (.next (.plain (.dup 2))
      (.next (.push [0xff] (by decide)) (.next (.plain .shr) (.next (.plain .shr)
      (.next (.plain (.dup 0)) (.next (.plain .mul) (.next (.plain (.swap 2)) (.next (.plain (.dup 3))
      (.next (.push [0x7f] (by decide)) (.next (.plain .shr) (.next (.plain (.dup 4))
      (.next (.push [0xff] (by decide)) (.next (.plain .shr) (.next (.plain .shr)
      (.next (.plain (.dup 0)) (.next (.plain .mul) (.next (.plain (.swap 4)) (.next (.plain (.dup 5))
      (.next (.push [0x7f] (by decide)) (.next (.plain .shr) (.next (.plain (.dup 6))
      (.next (.push [0xff] (by decide)) (.next (.plain .shr) (.next (.plain .shr)
      (.next (.plain (.dup 0)) (.next (.plain .mul) (.next (.plain (.swap 6)) (.next (.plain (.dup 7))
      (.next (.push [0x7f] (by decide)) (.next (.plain .shr) (.next (.plain (.dup 8))
      (.next (.push [0xff] (by decide)) (.next (.plain .shr) (.next (.plain .shr)
      (.next (.plain (.dup 0)) (.next (.plain .mul) (.next (.plain (.swap 8)) (.next (.plain (.dup 9))
      (.next (.push [0x7f] (by decide)) (.next (.plain .shr) (.next (.plain (.dup 10))
      (.next (.push [0xff] (by decide)) (.next (.plain .shr) (.next (.plain .shr)
      (.next (.plain (.dup 0)) (.next (.plain .mul) (.next (.plain (.swap 10)) (.next (.plain (.dup 11))
      (.next (.push [0x7f] (by decide)) (.next (.plain .shr) (.next (.plain (.dup 12))
      (.next (.push [0xff] (by decide)) (.next (.plain .shr) (.next (.plain .shr)
      (.next (.plain (.dup 0)) (.next (.plain .mul) (.next (.plain (.swap 12)) (.next (.plain (.dup 13))
      (.next (.plain (.dup 0)) (.next (.push [0x7f] (by decide)) (.next (.plain .shr)
      (.next (.plain (.swap 0)) (.next (.push [0xff] (by decide)) (.next (.plain .shr)
      (.next (.plain .shr) f))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) endN)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      r6 :: (r5 * r5) :: (r4 * r4) :: (r3 * r3) :: (r2 * r2) :: (r1 * r1) :: (r0 * r0) ::
        msb :: p :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (k : ∀ (nx : Frame.Run.Node) (r7 r8 r9 r10 r11 r12 r13 : U256),
      encode r7 = sqNext (encode r6) → encode r8 = sqNext (encode r7) →
      encode r9 = sqNext (encode r8) → encode r10 = sqNext (encode r9) →
      encode r11 = sqNext (encode r10) → encode r12 = sqNext (encode r11) →
      encode r13 = sqNext (encode r12) →
      SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack =
        r13 :: msb :: (r0 * r0) :: (r1 * r1) :: (r2 * r2) :: (r3 * r3) :: (r4 * r4) ::
          (r5 * r5) :: (r6 * r6) :: (r7 * r7) :: (r8 * r8) :: (r9 * r9) :: (r10 * r10) ::
          (r11 * r11) :: (r12 * r12) :: p :: retAddr :: rest →
      nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  iterate 10 step_cps
  norm_stack hst
  generalize hr7_eq : (((r6 * r6) >>> (Bytes.toU256 [0x7f]).toNat) >>>
      ((r6 * r6) >>> (Bytes.toU256 [0xff]).toNat).toNat) = r7 at hst
  have hr7 : encode r7 = sqNext (encode r6) := by rw [← hr7_eq]; exact sqNext_of_words r6
  clear hr7_eq
  iterate 10 step_cps
  norm_stack hst
  generalize hr8_eq : (((r7 * r7) >>> (Bytes.toU256 [0x7f]).toNat) >>>
      ((r7 * r7) >>> (Bytes.toU256 [0xff]).toNat).toNat) = r8 at hst
  have hr8 : encode r8 = sqNext (encode r7) := by rw [← hr8_eq]; exact sqNext_of_words r7
  clear hr8_eq
  iterate 10 step_cps
  norm_stack hst
  generalize hr9_eq : (((r8 * r8) >>> (Bytes.toU256 [0x7f]).toNat) >>>
      ((r8 * r8) >>> (Bytes.toU256 [0xff]).toNat).toNat) = r9 at hst
  have hr9 : encode r9 = sqNext (encode r8) := by rw [← hr9_eq]; exact sqNext_of_words r8
  clear hr9_eq
  iterate 10 step_cps
  norm_stack hst
  generalize hr10_eq : (((r9 * r9) >>> (Bytes.toU256 [0x7f]).toNat) >>>
      ((r9 * r9) >>> (Bytes.toU256 [0xff]).toNat).toNat) = r10 at hst
  have hr10 : encode r10 = sqNext (encode r9) := by rw [← hr10_eq]; exact sqNext_of_words r9
  clear hr10_eq
  iterate 10 step_cps
  norm_stack hst
  generalize hr11_eq : (((r10 * r10) >>> (Bytes.toU256 [0x7f]).toNat) >>>
      ((r10 * r10) >>> (Bytes.toU256 [0xff]).toNat).toNat) = r11 at hst
  have hr11 : encode r11 = sqNext (encode r10) := by rw [← hr11_eq]; exact sqNext_of_words r10
  clear hr11_eq
  iterate 10 step_cps
  norm_stack hst
  generalize hr12_eq : (((r11 * r11) >>> (Bytes.toU256 [0x7f]).toNat) >>>
      ((r11 * r11) >>> (Bytes.toU256 [0xff]).toNat).toNat) = r12 at hst
  have hr12 : encode r12 = sqNext (encode r11) := by rw [← hr12_eq]; exact sqNext_of_words r11
  clear hr12_eq
  iterate 11 step_cps
  norm_stack hst
  generalize hr13_eq : (((r12 * r12) >>> (Bytes.toU256 [0x7f]).toNat) >>>
      ((r12 * r12) >>> (Bytes.toU256 [0xff]).toNat).toNat) = r13 at hst
  have hr13 : encode r13 = sqNext (encode r12) := by rw [← hr13_eq]; exact sqNext_of_words r12
  clear hr13_eq
  exact k _ r7 r8 r9 r10 r11 r12 r13 hr7 hr8 hr9 hr10 hr11 hr12 hr13 hs hc hst hm

private theorem c83_phase3_cps {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {f : SFunc}
    {r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 msb p retAddr : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd
      (.next (.plain (.dup 0)) (.next (.plain .mul) (.next (.push [0xcd] (by decide))
      (.next (.plain .shr) (.next (.push [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide))
      (.next (.plain .and)
      (.next (.plain (.swap 13)) (.next (.push [0xcc] (by decide)) (.next (.plain .shr)
      (.next (.push [0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 12)) (.next (.push [0xcb] (by decide)) (.next (.plain .shr)
      (.next (.push [0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 11)) (.next (.push [0xca] (by decide)) (.next (.plain .shr)
      (.next (.push [0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 10)) (.next (.push [0xc9] (by decide)) (.next (.plain .shr)
      (.next (.push [0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 9)) (.next (.push [0xc8] (by decide)) (.next (.plain .shr)
      (.next (.push [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 8)) (.next (.push [0xc7] (by decide)) (.next (.plain .shr)
      (.next (.push [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 7)) (.next (.push [0xc6] (by decide)) (.next (.plain .shr)
      (.next (.push [0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 6)) (.next (.push [0xc5] (by decide)) (.next (.plain .shr)
      (.next (.push [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 5)) (.next (.push [0xc4] (by decide)) (.next (.plain .shr)
      (.next (.push [0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 4)) (.next (.push [0xc3] (by decide)) (.next (.plain .shr)
      (.next (.push [0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 3)) (.next (.push [0xc2] (by decide)) (.next (.plain .shr)
      (.next (.push [0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 2)) (.next (.push [0xc1] (by decide)) (.next (.plain .shr)
      (.next (.push [0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 1)) (.next (.push [0xc0] (by decide)) (.next (.plain .shr)
      (.next (.push [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (.next (.plain .and)
      (.next (.plain (.swap 0))
      (.next (.push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x80] (by decide))
      (.next (.plain .add) (.next (.push [0x40] (by decide)) (.next (.plain .shl)
      (.next (.plain .or) (.next (.plain .or) (.next (.plain .or) (.next (.plain .or)
      (.next (.plain .or) (.next (.plain .or) (.next (.plain .or) (.next (.plain .or)
      (.next (.plain .or) (.next (.plain .or) (.next (.plain .or) (.next (.plain .or)
      (.next (.plain .or) (.next (.plain .or) f)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) endN)
    (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      r13 :: msb :: (r0 * r0) :: (r1 * r1) :: (r2 * r2) :: (r3 * r3) :: (r4 * r4) ::
        (r5 * r5) :: (r6 * r6) :: (r7 * r7) :: (r8 * r8) :: (r9 * r9) :: (r10 * r10) ::
        (r11 * r11) :: (r12 * r12) :: p :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hr1 : encode r1 = sqNext (encode r0)) (hr2 : encode r2 = sqNext (encode r1))
    (hr3 : encode r3 = sqNext (encode r2)) (hr4 : encode r4 = sqNext (encode r3))
    (hr5 : encode r5 = sqNext (encode r4)) (hr6 : encode r6 = sqNext (encode r5))
    (hr7 : encode r7 = sqNext (encode r6)) (hr8 : encode r8 = sqNext (encode r7))
    (hr9 : encode r9 = sqNext (encode r8)) (hr10 : encode r10 = sqNext (encode r9))
    (hr11 : encode r11 = sqNext (encode r10)) (hr12 : encode r12 = sqNext (encode r11))
    (hr13 : encode r13 = sqNext (encode r12))
    (hmsb : encode msb = msbW (w p.toNat <<< 32))
    (hr0 : encode r0 = regW (w p.toNat <<< 32) (encode msb))
    (k : ∀ (nx : Frame.Run.Node) (log2U : U256),
      encode log2U = log2W p.toNat →
      SFunc.RunSpine cert nx f endN → nx.start.context = ctx →
      nx.start.state.stack = log2U :: p :: retAddr :: rest →
      nx.start.state.memory.ByteEq mem → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  iterate 6 step_cps
  generalize hb0_eq : U256.and (Bytes.toU256 [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r13 * r13) >>> (Bytes.toU256 [0xcd]).toNat) = b0 at hst
  have hb0 : encode b0 = sqBit (encode r13) 50 := by
    rw [← hb0_eq]
    exact sqBit_of_words r13 [0xcd] 50 (by decide) [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb0_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb1_eq : U256.and (Bytes.toU256 [0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r12 * r12) >>> (Bytes.toU256 [0xcc]).toNat) = b1 at hst
  have hb1 : encode b1 = sqBit (encode r12) 51 := by
    rw [← hb1_eq]
    exact sqBit_of_words r12 [0xcc] 51 (by decide) [0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb1_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb2_eq : U256.and (Bytes.toU256 [0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r11 * r11) >>> (Bytes.toU256 [0xcb]).toNat) = b2 at hst
  have hb2 : encode b2 = sqBit (encode r11) 52 := by
    rw [← hb2_eq]
    exact sqBit_of_words r11 [0xcb] 52 (by decide) [0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb2_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb3_eq : U256.and (Bytes.toU256 [0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r10 * r10) >>> (Bytes.toU256 [0xca]).toNat) = b3 at hst
  have hb3 : encode b3 = sqBit (encode r10) 53 := by
    rw [← hb3_eq]
    exact sqBit_of_words r10 [0xca] 53 (by decide) [0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb3_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb4_eq : U256.and (Bytes.toU256 [0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r9 * r9) >>> (Bytes.toU256 [0xc9]).toNat) = b4 at hst
  have hb4 : encode b4 = sqBit (encode r9) 54 := by
    rw [← hb4_eq]
    exact sqBit_of_words r9 [0xc9] 54 (by decide) [0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb4_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb5_eq : U256.and (Bytes.toU256 [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r8 * r8) >>> (Bytes.toU256 [0xc8]).toNat) = b5 at hst
  have hb5 : encode b5 = sqBit (encode r8) 55 := by
    rw [← hb5_eq]
    exact sqBit_of_words r8 [0xc8] 55 (by decide) [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb5_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb6_eq : U256.and (Bytes.toU256 [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r7 * r7) >>> (Bytes.toU256 [0xc7]).toNat) = b6 at hst
  have hb6 : encode b6 = sqBit (encode r7) 56 := by
    rw [← hb6_eq]
    exact sqBit_of_words r7 [0xc7] 56 (by decide) [0x01, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb6_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb7_eq : U256.and (Bytes.toU256 [0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r6 * r6) >>> (Bytes.toU256 [0xc6]).toNat) = b7 at hst
  have hb7 : encode b7 = sqBit (encode r6) 57 := by
    rw [← hb7_eq]
    exact sqBit_of_words r6 [0xc6] 57 (by decide) [0x02, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb7_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb8_eq : U256.and (Bytes.toU256 [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r5 * r5) >>> (Bytes.toU256 [0xc5]).toNat) = b8 at hst
  have hb8 : encode b8 = sqBit (encode r5) 58 := by
    rw [← hb8_eq]
    exact sqBit_of_words r5 [0xc5] 58 (by decide) [0x04, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb8_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb9_eq : U256.and (Bytes.toU256 [0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r4 * r4) >>> (Bytes.toU256 [0xc4]).toNat) = b9 at hst
  have hb9 : encode b9 = sqBit (encode r4) 59 := by
    rw [← hb9_eq]
    exact sqBit_of_words r4 [0xc4] 59 (by decide) [0x08, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb9_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb10_eq : U256.and (Bytes.toU256 [0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r3 * r3) >>> (Bytes.toU256 [0xc3]).toNat) = b10 at hst
  have hb10 : encode b10 = sqBit (encode r3) 60 := by
    rw [← hb10_eq]
    exact sqBit_of_words r3 [0xc3] 60 (by decide) [0x10, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb10_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb11_eq : U256.and (Bytes.toU256 [0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r2 * r2) >>> (Bytes.toU256 [0xc2]).toNat) = b11 at hst
  have hb11 : encode b11 = sqBit (encode r2) 61 := by
    rw [← hb11_eq]
    exact sqBit_of_words r2 [0xc2] 61 (by decide) [0x20, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb11_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb12_eq : U256.and (Bytes.toU256 [0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r1 * r1) >>> (Bytes.toU256 [0xc1]).toNat) = b12 at hst
  have hb12 : encode b12 = sqBit (encode r1) 62 := by
    rw [← hb12_eq]
    exact sqBit_of_words r1 [0xc1] 62 (by decide) [0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb12_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hb13_eq : U256.and (Bytes.toU256 [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00])
    ((r0 * r0) >>> (Bytes.toU256 [0xc0]).toNat) = b13 at hst
  have hb13 : encode b13 = sqBit (encode r0) 63 := by
    rw [← hb13_eq]
    exact sqBit_of_words r0 [0xc0] 63 (by decide) [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)
  clear hb13_eq
  iterate 5 step_cps
  norm_stack hst
  generalize hm0_eq :
      (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x80] + msb) <<<
        (Bytes.toU256 [0x40]).toNat = m0 at hst
  have hm0 : encode m0 = (msbW (w p.toNat <<< 32) - w 128) <<< 64 := by
    rw [← hm0_eq, encode_shiftLeft, encode_add, BitVec.add_comm, hmsb,
      show encode (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x80]) = -w 128 by
        decide +kernel,
      ← BitVec.sub_eq_add_neg, show (encode (Bytes.toU256 [0x40])).toNat = 64 by decide]
  clear hm0_eq
  iterate 14 step_cps
  generalize hlog_eq : ((((((((((((((m0.or b13).or b12).or b11).or b10).or b9).or b8).or b7).or
      b6).or b5).or b4).or b3).or b2).or b1).or b0) = log2U at hst
  have hlog2 : encode log2U = log2W p.toNat := by
    rw [← hlog_eq]
    exact encode_log_words r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 msb
      b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 m0
      hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr13 p.toNat hmsb hr0
      hm0 hb13 hb12 hb11 hb10 hb9 hb8 hb7 hb6 hb5 hb4 hb3 hb2 hb1 hb0
  clear hlog_eq hm0 hb13 hb12 hb11 hb10 hb9 hb8 hb7 hb6 hb5 hb4 hb3 hb2 hb1 hb0
  exact k _ log2U hlog2 hs hc hst hm

private theorem c83_spec {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P : Frame.Run.Node → Prop} {ctx : CallContext} {r0 msb p retAddr : U256}
    {rest : List U256} {mem : Memory}
    (hs : SFunc.RunSpine cert nd t_46a9_c83 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = r0 :: msb :: p :: retAddr :: rest)
    (hm : nd.start.state.memory.ByteEq mem)
    (hp1 : minSqrtPrice ≤ p.toNat) (hp2 : p.toNat < maxSqrtPrice)
    (hmsb : encode msb = msbW (w p.toNat <<< 32))
    (hr0 : encode r0 = regW (w p.toNat <<< 32) (encode msb)) :
    SpineSeg P
      (fun mid => ∃ r : U256,
        Blanc.CL.TickMath.getTickAtSqrtPrice p.toNat = some ((r.toInt).bmod (2 ^ 24)) ∧
        mid.start.state.stack = r :: rest ∧ mid.start.state.memory.ByteEq mem)
      nd endN := by
  dsimp only [t_46a9_c83] at hs
  apply cps_dest hs hc hst hm; intro nx hs hc hst hm
  refine sqBlockA_cps hs hc hst hm fun nx r1 hr1 hs hc hst hm => ?_
  refine sqBlockA_cps hs hc hst hm fun nx r2 hr2 hs hc hst hm => ?_
  refine sqBlockA_cps hs hc hst hm fun nx r3 hr3 hs hc hst hm => ?_
  refine sqBlockA_cps hs hc hst hm fun nx r4 hr4 hs hc hst hm => ?_
  refine sqBlockA_cps hs hc hst hm fun nx r5 hr5 hs hc hst hm => ?_
  refine sqBlockA_cps hs hc hst hm fun nx r6 hr6 hs hc hst hm => ?_
  refine c83_phase2_cps hs hc hst hm fun nx r7 r8 r9 r10 r11 r12 r13 hr7 hr8 hr9 hr10 hr11 hr12 hr13
      hs hc hst hm => ?_
  refine c83_phase3_cps hs hc hst hm hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr13
      hmsb hr0 fun nx log2U hlog2 hs hc hst hm => ?_
  exact c83_tail_spec hs hc hst hm hp1 hp2 hlog2

/-! ### `TickMath.getTickAtSqrtPrice` on the bytes (`c158`) -/

private theorem domain_of_gtCheck {x : U256} (hx : x.toNat < 2 ^ 160)
    (hgt : ((x + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xfd, 0x89, 0x5d]).and
        (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])).gtCheck
        (Bytes.toU256 [0xff, 0xfd, 0x89, 0x63, 0xef, 0xd1, 0xfc, 0x6a,
          0x50, 0x64, 0x88, 0x49, 0x5d, 0x95, 0x1d, 0x51,
          0x63, 0x96, 0x16, 0x82]) = 0) :
    minSqrtPrice ≤ x.toNat ∧ x.toNat < maxSqrtPrice := by
  have hbound : ((x + Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xfd, 0x89, 0x5d]).and
        (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff])).toNat ≤
      maxSqrtPrice - minSqrtPrice - 1 := by
    have hnot := U256.not_lt_of_ltCheck_eq_zero hgt
    rw [U256.lt_iff_toNat_lt_toNat,
      show (Bytes.toU256 [0xff, 0xfd, 0x89, 0x63, 0xef, 0xd1, 0xfc, 0x6a,
        0x50, 0x64, 0x88, 0x49, 0x5d, 0x95, 0x1d, 0x51,
        0x63, 0x96, 0x16, 0x82]).toNat =
        maxSqrtPrice - minSqrtPrice - 1 by decide +kernel] at hnot
    omega
  rw [show (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]) =
      mask160W from rfl, toNat_and_mask160, toNat_add_lt,
    show (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfe, 0xff, 0xfd, 0x89, 0x5d]).toNat =
      2 ^ 256 - minSqrtPrice by decide +kernel] at hbound
  have hmin : minSqrtPrice = 4295128739 := rfl
  have hmax : maxSqrtPrice = 1461446703485210103287273052203988822378723970342 := rfl
  have hdvd : (2 : Nat) ^ 160 ∣ 2 ^ 256 := Nat.pow_dvd_pow 2 (by decide)
  rw [Nat.mod_mod_of_dvd _ hdvd] at hbound
  by_cases hlt : x.toNat < minSqrtPrice
  · have hm : (x.toNat + (2 ^ 256 - minSqrtPrice)) % 2 ^ 160 =
        2 ^ 160 - minSqrtPrice + x.toNat := by
      have : x.toNat + (2 ^ 256 - minSqrtPrice) =
          (2 ^ 160 - minSqrtPrice + x.toNat) + (2 ^ 96 - 1) * 2 ^ 160 := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm] at hbound
    omega
  · have hm : (x.toNat + (2 ^ 256 - minSqrtPrice)) % 2 ^ 160 = x.toNat - minSqrtPrice := by
      have : x.toNat + (2 ^ 256 - minSqrtPrice) =
          (x.toNat - minSqrtPrice) + 2 ^ 96 * 2 ^ 160 := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm] at hbound
    omega

private theorem encode_price_shl32 {x : U256} (hx : x.toNat < 2 ^ 160) :
    encode (U256.and (x <<< (Bytes.toU256 [0x20]).toNat)
      (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00])) =
      w x.toNat <<< 32 := by
  have hsh : encode (x <<< (Bytes.toU256 [0x20]).toNat) = w x.toNat <<< 32 := by
    rw [encode_shiftLeft, show (encode (Bytes.toU256 [0x20])).toNat = 32 by decide]
    rfl
  rw [encode_and, hsh,
    show encode (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00]) =
      w ((2 ^ 160 - 1) * 2 ^ 32) by decide +kernel]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ofNat, BitVec.getLsbD_shiftLeft,
    hi, decide_true, Bool.true_and]
  by_cases hi32 : i < 32
  · rw [decide_eq_true hi32, Bool.not_true, Bool.false_and, Bool.false_and]
  · have hm : ((2 ^ 160 - 1) * 2 ^ 32).testBit i = decide (i < 192) := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
      by_cases hi192 : i < 192
      · rw [decide_eq_true hi192]
        have h160 : ∀ j < 160, (2 ^ 160 - 1).testBit j = true := by decide +kernel
        exact h160 (i - 32) (by omega)
      · rw [decide_eq_false hi192]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 2 ^ 160 - 1 < 2 ^ 160) (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hm]
    by_cases hi192 : i < 192
    · rw [decide_eq_true hi192, Bool.and_true]
    · have hx0 : x.toNat.testBit (i - 32) = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [decide_eq_false hi192, Bool.and_false, hx0, Bool.and_false, Bool.and_false]

/-- **`TickMath.getTickAtSqrtPrice(uint160)` on the bytes**: returns the tick of
`Blanc/CL`'s `TickMath.getTickAtSqrtPrice` (`c158_spec : c158Spec`). -/
theorem c158_spec : c158Spec := by
  intro nd endN P x retAddr rest mem hx hs hst hm
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_45fc_c158] at hs
  step_cps_all
  apply cps_branch hs hc hst hm
  · intro nx hgt hs hc hst hm
    obtain ⟨hp1, hp2⟩ := domain_of_gtCheck hx hgt
    dsimp only [t_4650_c158] at hs
    step_cps_all
    set price := U256.and (x <<< (Bytes.toU256 [0x20]).toNat)
      (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
        0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00])
    have hprice : encode price = w x.toNat <<< 32 := encode_price_shl32 hx
    have hprice_pos : 0 < price.toNat := by
      have hp1' : 2 ^ 32 ≤ x.toNat := by unfold minSqrtPrice at hp1; omega
      have h192 : (2 ^ 160 : Nat) * 2 ^ 32 < 2 ^ 256 := by decide
      rw [← encode_toNat, hprice, BitVec.toNat_shiftLeft,
        show (w x.toNat).toNat = x.toNat by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))],
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
          exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx (by positivity)) h192)]
      exact Nat.mul_pos (by omega) (by positivity)
    have hprice_ne : price ≠ 0 := fun h0 => by
      rw [h0, show (0 : U256).toNat = 0 by decide] at hprice_pos
      omega
    refine cps_callNext hs hc hst hm
      (fun nx' g' endK hg' hs' _ hst' hm' => by
        rw [show cert.prog[176]? = some t_5bdb_c176 from rfl] at hg'
        obtain ⟨rfl⟩ := Option.some.inj hg'
        exact c176_spec hs' rfl hst' hm' hprice_ne)
      fun nx' mid _ _ _ _ _ _ hmctx hq hs2 => ?_
    obtain ⟨msb, hmsb_log, hst', hm'⟩ := hq
    have hmsb_lt : msb.toNat < 256 := by
      have h192 : (2 ^ 160 : Nat) * 2 ^ 32 < 2 ^ 256 := by decide
      have hp_eq : price.toNat = x.toNat * 2 ^ 32 := by
        rw [← encode_toNat, hprice, BitVec.toNat_shiftLeft,
          show (w x.toNat).toNat = x.toNat by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide))],
          Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by
            exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right hx (by positivity)) h192)]
      have hp1' : 2 ^ 32 ≤ x.toNat := by unfold minSqrtPrice at hp1; omega
      have hm2 := Blanc.CL.TickMath.log2_price_bounds hp1' hx
      rw [hmsb_log, hp_eq]
      omega
    have hmsb : encode msb = msbW (w x.toNat <<< 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [encode_toNat, hmsb_log, msbW_toNat (by rw [← hprice, encode_toNat]; exact hprice_pos),
        ← hprice, encode_toNat]
    have hs := hs2
    have hc := hmctx
    have hst := hst'
    have hm := hm'
    dsimp only [t_4679_c158] at hs
    step_cps_all
    norm_stack hst
    rw [and_ff_of_lt_256 hmsb_lt] at hst
    apply cps_branch hs hc hst hm
    · intro nx hge hs hc hst hm
      have hge' : 128 ≤ msb.toNat := by
        have hnot := U256.not_lt_of_ltCheck_eq_zero hge
        rw [U256.lt_iff_toNat_lt_toNat, show (Bytes.toU256 [0x80]).toNat = 128 by decide] at hnot
        omega
      dsimp only [t_4684_c158] at hs
      iterate 5 step_cps
      refine c83_spec hs hc hst hm hp1 hp2 hmsb ?_
      unfold regW
      rw [ite_eq_left (by rw [encode_toNat]; exact hge'), ← hprice, encode_shiftRight,
        encode_add,
        show encode (Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
          0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x81]) =
          -w 127 by decide +kernel,
        ← BitVec.sub_eq_add_neg]
    · intro nx hlt hs hc hst hm
      have hlt' : msb.toNat < 128 := by
        by_contra hnot
        exact hlt (U256.ltCheck_eq_zero_iff.mpr (by
          rw [U256.lt_iff_toNat_lt_toNat, show (Bytes.toU256 [0x80]).toNat = 128 by decide]
          omega))
      dsimp only [t_48d4_c158] at hs
      step_cps_all
      apply cps_jump hs hc hst hm
      intro nx' g hg hs' hc' hst' hm'
      rw [show cert.prog[83]? = some t_46a9_c83 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      refine c83_spec hs' hc' hst' hm' hp1 hp2 hmsb ?_
      unfold regW
      rw [ite_eq_right (by rw [encode_toNat]; omega), ← hprice, encode_shiftLeft,
        encode_sub, show encode (Bytes.toU256 [0x7f]) = w 127 by decide]
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

/-! ### Complete `IterRules` instance -/

/-- **All ten carried rules of `swapIter_spec` discharged on the PoolManager bytecode.** -/
theorem iterRules_instance : IterRules where
  c158 := c158_spec
  c177 := c177_spec
  c178 := c178_spec
  c179 := c179_spec
  c180 := c180_spec
  c181 := c181_spec
  c183 := c183_spec
  c187 := c187_spec
  c191 := c191_spec
  c192 := c192_spec

end Blanc.Lift.UniswapV4.PoolManager
