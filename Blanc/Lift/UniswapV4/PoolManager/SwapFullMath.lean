import Blanc.Lift.UniswapV4.PoolManager.SwapIterRules

/-!
# `FullMath.mulDiv` on the bytes (`c191`, `c177`, `c187`, `c182`)

Proves the bytecode specifications of the `FullMath` entries carried by `IterRules`:
* `c191_spec`: `FullMath.mulDiv(x, y, z)` (`t_5943_c191`), Remco Bloemen's 512-bit trick +
  2-adic splitting + 6-step Hensel-Newton inverse mod `2^256`;
* `c177_spec`: `FullMath.mulDiv(x, y, 10^6)` (`t_5785_c177`), with constant-folded `k = 6` and
  inverse mod `2^256`;
* `c187_spec`: `FullMath.mulDiv(x, Q96, y)` (`t_588a_c187`), instantiating the general 512-bit
  formula at `(x, Q96, y)`;
* `c182_spec`: `FullMath.mulDivRoundingUp(x, y, z)`, via `c182_of_c191`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation Blanc.CL.FullMath

/-! ### Constants, comparisons, `cps_ternary`, and `Q96` shift -/

private def maxU256 : U256 :=
  Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
    255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]

private def q96W : U256 :=
  Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def e6W : U256 := Bytes.toU256 [15, 66, 64]

private def inv15625W : U256 :=
  Bytes.toU256 [222, 143, 108, 239, 237, 99, 69, 73, 182, 44, 119, 87, 79, 114, 46, 26, 197, 126,
    35, 242, 77, 143, 213, 203, 121, 15, 182, 86, 104, 194, 97, 57]

private theorem maxU256_ne_zero : maxU256 ≠ 0 := by decide

private theorem maxU256_toNat : maxU256.toNat = 2 ^ 256 - 1 := by decide

private theorem q96W_toNat : q96W.toNat = Blanc.CL.SqrtPriceMath.q96 := by decide

private theorem e6W_ne_zero : e6W ≠ 0 := by decide

private theorem e6W_toNat : e6W.toNat = 1000000 := by decide

private theorem mul_inv15625W : (Nat.toU256 15625 * inv15625W).toNat = 1 := by decide

private theorem maxU256_def :
    Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
      255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] = maxU256 := rfl

private theorem q96W_def :
    Bytes.toU256 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] = q96W := rfl

private theorem e6W_def : Bytes.toU256 [15, 66, 64] = e6W := rfl

private theorem inv15625W_def :
    Bytes.toU256 [222, 143, 108, 239, 237, 99, 69, 73, 182, 44, 119, 87, 79, 114, 46, 26, 197, 126,
      35, 242, 77, 143, 213, 203, 121, 15, 182, 86, 104, 194, 97, 57] = inv15625W := rfl

private theorem gtCheck_eq (a b : U256) :
    a.gtCheck b = if b.toNat < a.toNat then Bytes.toU256 [1] else Bytes.toU256 [] := by
  by_cases h : b.toNat < a.toNat
  · rw [ite_eq_left h]
    unfold U256.gtCheck
    rw [ite_eq_left (U256.lt_iff_toNat_lt_toNat.mpr h)]
    rfl
  · rw [ite_eq_right h]
    exact U256.gtCheck_eq_zero_iff.mpr (fun h' => h (U256.lt_iff_toNat_lt_toNat.mp h'))

private theorem shiftLeft_q96 (x : U256) :
    x <<< (Bytes.toU256 [96]).toNat = x * q96W := by
  apply U256.toNat_inj
  rw [U256.toNat_shiftLeft, show (Bytes.toU256 [96]).toNat = 96 by decide, Nat.shiftLeft_eq,
    U256.toNat_mul, q96W_toNat, show Blanc.CL.SqrtPriceMath.q96 = 2 ^ 96 from rfl, Nat.lowBits_eq]

private theorem cps_ternary {c : Cert} {nd : Frame.Run.Node} {f : SFunc} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {mem : Memory}
    {op : PlainOp} {fn : U256 → U256 → U256 → U256} {cost : Nat} {x y z : U256}
    {rest : List U256} (hne : op ≠ .sstore) (hf : PlainOp.family op = .word (.ternary fn cost))
    (hs : SFunc.RunSpine c nd (.next (.plain op) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = x :: y :: z :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (k : ∀ nx, SFunc.RunSpine c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = fn x y z :: rest → nx.start.state.memory.ByteEq mem →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN :=
  cpsW_ternary hne hf hs hctx hst hmem rfl (fun nx hs' hc' hst' hm' _ => k nx hs' hc' hst' hm')

private theorem toNat_sub_emod (x y : U256) :
    ((x - y).toNat : Int) % (2 ^ 256 : Int) = ((x.toNat : Int) - (y.toNat : Int)) % (2 ^ 256 : Int) := by
  rw [← encode_toNat (x - y), encode_sub, BitVec.toNat_sub, encode_toNat, encode_toNat]
  have hx := U256.toNat_lt x
  have hy := U256.toNat_lt y
  rw [Int.natCast_emod, Int.natCast_add, Int.natCast_sub (by omega)]
  have hpow : (((2 ^ 256 : Nat) : Int)) = (2 ^ 256 : Int) := by decide
  rw [hpow, Int.emod_emod]
  omega

private theorem toNat_sub_eq_wrap (x y : U256) :
    (x - y).toNat = if y.toNat ≤ x.toNat then x.toNat - y.toNat else 2 ^ 256 + x.toNat - y.toNat := by
  rw [← encode_toNat (x - y), encode_sub, BitVec.toNat_sub, encode_toNat, encode_toNat]
  have hx := U256.toNat_lt x
  have hy := U256.toNat_lt y
  by_cases h : y.toNat ≤ x.toNat
  · rw [ite_eq_left h, show 2 ^ 256 - y.toNat + x.toNat = (x.toNat - y.toNat) + 2 ^ 256 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [ite_eq_right h, Nat.mod_eq_of_lt (by omega)]
    omega

/-! ### 512-bit multiplication and remainder subtraction -/

private theorem mul512_hi (a b : U256) :
    (U256.mulmod a b maxU256 - a * b - (U256.mulmod a b maxU256).ltCheck (a * b)).toNat =
      a.toNat * b.toNat / 2 ^ 256 := by
  have ha := U256.toNat_lt a
  have hb := U256.toNat_lt b
  set P := a.toNat * b.toNat
  have hP_le : P ≤ (2 ^ 256 - 2) * 2 ^ 256 + 1 := by
    have hmul := Nat.mul_le_mul (Nat.le_pred_of_lt ha) (Nat.le_pred_of_lt hb)
    have hsq : (2 ^ 256 - 1) * (2 ^ 256 - 1) = (2 ^ 256 - 2) * 2 ^ 256 + 1 := by decide
    exact Nat.le_trans hmul (Nat.le_of_eq hsq)
  have hdiv_lt : P / 2 ^ 256 < 2 ^ 256 - 1 := by omega
  have hp0 : (a * b).toNat = P % 2 ^ 256 := by rw [U256.toNat_mul, Nat.lowBits_eq]
  have hmm : (U256.mulmod a b maxU256).toNat = P % (2 ^ 256 - 1) := by
    rw [U256.toNat_mulmod maxU256_ne_zero, maxU256_toNat]
  have hP_eq : P = P / 2 ^ 256 * (2 ^ 256 - 1) + (P / 2 ^ 256 + P % 2 ^ 256) := by
    have hdm := (Nat.div_add_mod P (2 ^ 256)).symm
    have h1 : (2 ^ 256 : Nat) = (2 ^ 256 - 1) + 1 := by decide
    have hmul : 2 ^ 256 * (P / 2 ^ 256) = P / 2 ^ 256 * (2 ^ 256 - 1) + P / 2 ^ 256 := by
      calc 2 ^ 256 * (P / 2 ^ 256)
          = ((2 ^ 256 - 1) + 1) * (P / 2 ^ 256) := congrArg (· * (P / 2 ^ 256)) h1
        _ = (2 ^ 256 - 1) * (P / 2 ^ 256) + 1 * (P / 2 ^ 256) := Nat.add_mul _ _ _
        _ = P / 2 ^ 256 * (2 ^ 256 - 1) + P / 2 ^ 256 := by rw [Nat.mul_comm (2 ^ 256 - 1), Nat.one_mul]
    rw [hdm, hmul]
    omega
  have hmm_eq : (U256.mulmod a b maxU256).toNat =
      (P / 2 ^ 256 + (a * b).toNat) % (2 ^ 256 - 1) := by
    rw [hmm, hp0]
    conv_lhs => rw [hP_eq]
    rw [Nat.add_comm (P / 2 ^ 256 * _), Nat.add_mul_mod_self_right]
  have hlt0 := U256.toNat_lt (a * b)
  rw [ltCheck_eq]
  by_cases hwrap : P / 2 ^ 256 + (a * b).toNat < 2 ^ 256 - 1
  · have hmmv : (U256.mulmod a b maxU256).toNat = P / 2 ^ 256 + (a * b).toNat := by
      rw [hmm_eq, Nat.mod_eq_of_lt hwrap]
    have hnot : ¬ (U256.mulmod a b maxU256).toNat < (a * b).toNat := by omega
    rw [ite_eq_right hnot, show Bytes.toU256 [] = (0 : U256) from rfl, U256.sub_zero]
    rw [toNat_sub_eq_wrap, ite_eq_left (by omega)]
    omega
  · have hmmv : (U256.mulmod a b maxU256).toNat = P / 2 ^ 256 + (a * b).toNat - (2 ^ 256 - 1) := by
      rw [hmm_eq, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have hltm : (U256.mulmod a b maxU256).toNat < (a * b).toNat := by omega
    rw [ite_eq_left hltm, show Bytes.toU256 [1] = (1 : U256) from rfl]
    have hsub1 : (U256.mulmod a b maxU256 - a * b).toNat = P / 2 ^ 256 + 1 := by
      rw [toNat_sub_eq_wrap, ite_eq_right (by omega)]
      omega
    rw [toNat_sub_eq_wrap, hsub1, show (1 : U256).toNat = 1 by decide, ite_eq_left (by omega)]
    omega

private theorem sub512_rem (a b d : U256) (hd : d ≠ 0)
    (_hlt : a.toNat * b.toNat / 2 ^ 256 < d.toNat) :
    let p0 := a * b
    let p1 := U256.mulmod a b maxU256 - p0 - (U256.mulmod a b maxU256).ltCheck p0
    let rem := U256.mulmod a b d
    let p1' := p1 - rem.gtCheck p0
    let p0' := p0 - rem
    p1'.toNat * 2 ^ 256 + p0'.toNat = d.toNat * (a.toNat * b.toNat / d.toNat) := by
  intro p0 p1 rem p1' p0'
  have hp0 : p0.toNat = a.toNat * b.toNat % 2 ^ 256 := by
    rw [U256.toNat_mul, Nat.lowBits_eq]
  have hp1 : p1.toNat = a.toNat * b.toNat / 2 ^ 256 := mul512_hi a b
  have hrem : rem.toNat = a.toNat * b.toNat % d.toNat := U256.toNat_mulmod hd
  have hP : p1.toNat * 2 ^ 256 + p0.toNat = a.toNat * b.toNat := by
    rw [hp1, hp0, Nat.mul_comm _ (2 ^ 256), Nat.div_add_mod]
  have hmul : d.toNat * (a.toNat * b.toNat / d.toNat) + rem.toNat = a.toNat * b.toNat := by
    rw [hrem, Nat.div_add_mod]
  have hrem_le : rem.toNat ≤ a.toNat * b.toNat := by rw [← hmul]; omega
  dsimp only [p1', p0']
  rw [gtCheck_eq]
  by_cases hborrow : p0.toNat < rem.toNat
  · have hp1_pos : 1 ≤ p1.toNat := by
      by_contra hp1z
      have hp1_0 : p1.toNat = 0 := by omega
      rw [hp1_0, Nat.zero_mul, Nat.zero_add] at hP
      omega
    have hp1_sub : (p1 - Bytes.toU256 [1]).toNat = p1.toNat - 1 := by
      rw [toNat_sub_eq_wrap, show (Bytes.toU256 [1]).toNat = 1 by decide, ite_eq_left hp1_pos]
    have hp0_sub : (p0 - rem).toNat = 2 ^ 256 + p0.toNat - rem.toNat := by
      rw [toNat_sub_eq_wrap, ite_eq_right (by omega)]
    rw [ite_eq_left hborrow, hp1_sub, hp0_sub, Nat.sub_mul, Nat.one_mul]
    have h256_le : 2 ^ 256 ≤ p1.toNat * 2 ^ 256 := Nat.le_mul_of_pos_left _ hp1_pos
    have hrem_lt := U256.toNat_lt rem
    omega
  · have hp0_sub : (p0 - rem).toNat = p0.toNat - rem.toNat := by
      rw [toNat_sub_eq_wrap, ite_eq_left (by omega)]
    rw [ite_eq_right hborrow, show Bytes.toU256 [] = (0 : U256) from rfl, U256.sub_zero, hp0_sub]
    omega

/-! ### 2-adic factorization, disjoint-bit OR, and Newton-Hensel modular inverse -/

private theorem lowest_set_bit_exists {n : Nat} (hne : n ≠ 0) (hlt : n < 2 ^ 256) :
    ∃ k < 256, n.testBit k = true ∧ ∀ j < k, n.testBit j = false := by
  have hex : ∃ k, n.testBit k = true := by
    by_contra hnone
    apply hne
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.zero_testBit]
    cases hb : n.testBit j
    · rfl
    · exact False.elim (hnone ⟨j, hb⟩)
  let k := Nat.find hex
  have hk : n.testBit k = true := Nat.find_spec hex
  have hlt256 : k < 256 := by
    by_contra hge
    have hf : n.testBit k = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by omega) (by omega)))
    rw [hk] at hf
    cases hf
  exact ⟨k, hlt256, hk, fun j hj => Bool.eq_false_iff.mpr (Nat.find_min hex hj)⟩

private theorem dvd_two_pow_of_low_zero {n k : Nat} (hlow : ∀ j < k, n.testBit j = false) :
    2 ^ k ∣ n := by
  rw [Nat.dvd_iff_mod_eq_zero]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
  by_cases hj : j < k
  · rw [decide_eq_true hj, Bool.true_and, hlow j hj]
  · rw [decide_eq_false hj, Bool.false_and]

private theorem div_two_pow_odd_of_testBit {n k : Nat} (hk : n.testBit k = true) :
    (n / 2 ^ k) % 2 = 1 := by
  rw [← Nat.shiftRight_eq_div_pow]
  set q := n >>> k
  have h0 : q.testBit 0 = true := by rw [Nat.testBit_shiftRight, Nat.add_zero]; exact hk
  have hmod : q % 2 < 2 := Nat.mod_lt q (by decide)
  by_cases hodd : q % 2 = 1
  · exact hodd
  · have hz : q % 2 = 0 := by omega
    have h2 : q = (q / 2) * 2 := by omega
    have htb : q.testBit 0 = false := by
      rw [h2, ← Nat.shiftLeft_eq _ 1, Nat.testBit_shiftLeft, decide_eq_false (by omega),
        Bool.false_and]
    rw [h0] at htb
    cases htb

private theorem toNat_or_disjoint {a b : U256} {m : Nat}
    (ha : a.toNat < 2 ^ m) (hb : 2 ^ m ∣ b.toNat) :
    (U256.or a b).toNat = a.toNat + b.toNat := by
  rw [U256.toNat_or]
  obtain ⟨c, hc⟩ := hb
  rw [hc, Nat.mul_comm (2 ^ m) c]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  by_cases hi : i < m
  · have hmod : (a.toNat + c * 2 ^ m) % 2 ^ m = a.toNat := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
    have hbf : (c * 2 ^ m).testBit i = false := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
      simp only [show ¬ m ≤ i by omega, decide_false, Bool.false_and]
    rw [hbf, Bool.or_false]
    conv_lhs => rw [← hmod, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and]
  · have haf : a.toNat.testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    have hdiv : (a.toNat + c * 2 ^ m) / 2 ^ m = c := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos m), Nat.div_eq_of_lt ha, Nat.zero_add]
    have hshr1 : (a.toNat + c * 2 ^ m).testBit i = c.testBit (i - m) := by
      conv_lhs => rw [show i = m + (i - m) by omega]
      rw [← Nat.testBit_shiftRight, Nat.shiftRight_eq_div_pow, hdiv]
    have hshr2 : (c * 2 ^ m).testBit i = c.testBit (i - m) := by
      rw [← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, decide_eq_true (by omega), Bool.true_and]
    rw [haf, Bool.false_or, hshr1, hshr2]

private theorem hensel_base (d : U256) (hodd : d.toNat % 2 = 1) :
    (16 : Int) ∣ (1 - (d.toNat : Int) * (((Bytes.toU256 [3] * d).xor (Bytes.toU256 [2])).toNat : Int)) := by
  have h16_pow : (16 : Nat) = 2 ^ 4 := by decide
  have hlt16 : ∀ v < 16, v ^^^ 2 < 16 := by decide
  have hx : ((Bytes.toU256 [3] * d).xor (Bytes.toU256 [2])).toNat % 16 =
      ((3 * (d.toNat % 16)) % 16) ^^^ 2 := by
    have hmod_mul : (3 * d.toNat % 2 ^ 256) % 16 = 3 * (d.toNat % 16) % 16 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2 ^ 256), Nat.mul_mod, show 3 % 16 = 3 by decide]
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < 4
    · have hbi : (3 * d.toNat % 2 ^ 256).testBit i = (3 * (d.toNat % 16) % 16).testBit i := by
        have ht := Nat.testBit_mod_two_pow (3 * d.toNat % 2 ^ 256) 4 i
        rw [decide_eq_true hi, Bool.true_and, ← h16_pow, hmod_mul] at ht
        exact ht.symm
      rw [h16_pow, Nat.testBit_mod_two_pow, decide_eq_true hi, Bool.true_and, U256.toNat_xor,
        Nat.testBit_xor, Nat.testBit_xor, U256.toNat_mul, show (Bytes.toU256 [3]).toNat = 3 by decide,
        show (Bytes.toU256 [2]).toNat = 2 by decide, Nat.lowBits_eq, hbi, ← h16_pow]
    · have h4i : 4 ≤ i := Nat.le_of_not_lt hi
      have hf1 : (((Bytes.toU256 [3] * d).xor (Bytes.toU256 [2])).toNat % 16).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 16))
          (by rw [h16_pow]; exact Nat.pow_le_pow_right (by omega) h4i))
      have hf2 : (((3 * (d.toNat % 16)) % 16) ^^^ 2).testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (hlt16 _ (Nat.mod_lt _ (by decide : 0 < 16)))
          (by rw [h16_pow]; exact Nat.pow_le_pow_right (by omega) h4i))
      rw [hf1, hf2]
  have hdmod : d.toNat % 16 % 2 = 1 := by omega
  have hdec : ∀ v < 16, v % 2 = 1 → (v * Nat.xor (3 * v % 16) 2) % 16 = 1 := by decide
  have hmulNat : (d.toNat * ((Bytes.toU256 [3] * d).xor (Bytes.toU256 [2])).toNat) % 16 = 1 := by
    rw [Nat.mul_mod, hx]
    exact hdec (d.toNat % 16) (Nat.mod_lt _ (by decide)) hdmod
  have hmulInt : ((d.toNat : Int) * (((Bytes.toU256 [3] * d).xor (Bytes.toU256 [2])).toNat : Int)) % 16 = 1 := by
    rw [← Int.natCast_mul, show (16 : Int) = ((16 : Nat) : Int) from rfl, ← Int.natCast_emod, hmulNat]
    decide
  refine Int.dvd_of_emod_eq_zero ?_
  rw [Int.sub_emod, hmulInt]
  decide

private theorem hensel_step {m : Nat} (hm : 2 * m ≤ 256) (d inv : U256)
    (hdvd : ((2 ^ m : Nat) : Int) ∣ (1 - (d.toNat : Int) * (inv.toNat : Int))) :
    ((2 ^ (2 * m) : Nat) : Int) ∣
      (1 - (d.toNat : Int) * (((Bytes.toU256 [2] - d * inv) * inv).toNat : Int)) := by
  obtain ⟨c, hc⟩ := hdvd
  have hsq : ((2 ^ (2 * m) : Nat) : Int) ∣ (1 - (d.toNat : Int) * (inv.toNat : Int)) ^ 2 := by
    refine ⟨c * c, ?_⟩
    rw [hc, show (2 * m : Nat) = m + m by omega, Nat.pow_add, Int.natCast_mul]
    ring
  have hid : (1 - (d.toNat : Int) * (inv.toNat : Int)) ^ 2 =
      1 - (d.toNat : Int) * ((2 - (d.toNat : Int) * (inv.toNat : Int)) * (inv.toNat : Int)) := by
    ring
  have hdvd256 : ((2 ^ (2 * m) : Nat) : Int) ∣ (2 ^ 256 : Int) := by
    norm_cast
    exact Nat.pow_dvd_pow 2 hm
  have hpow256 : (((2 ^ 256 : Nat) : Int)) = (2 ^ 256 : Int) := by decide
  have hsub := toNat_sub_emod (Bytes.toU256 [2]) (d * inv)
  have hmod : (((Bytes.toU256 [2] - d * inv) * inv).toNat : Int) % ((2 ^ (2 * m) : Nat) : Int) =
      ((2 - (d.toNat : Int) * (inv.toNat : Int)) * (inv.toNat : Int)) % ((2 ^ (2 * m) : Nat) : Int) := by
    rw [← Int.emod_emod_of_dvd (((_ : U256).toNat : Int)) hdvd256,
      ← Int.emod_emod_of_dvd ((2 - _ * _) * _) hdvd256]
    apply congrArg (· % ((2 ^ (2 * m) : Nat) : Int))
    rw [U256.toNat_mul, Nat.lowBits_eq, Int.natCast_emod, hpow256, Int.emod_emod,
      Int.natCast_mul, Int.mul_emod, hsub, show (Bytes.toU256 [2]).toNat = 2 by decide,
      U256.toNat_mul, Nat.lowBits_eq, Int.natCast_emod, hpow256, Int.sub_emod, Int.emod_emod,
      ← Int.sub_emod, ← Int.mul_emod]
    rfl
  refine Int.dvd_of_emod_eq_zero ?_
  rw [Int.sub_emod, Int.mul_emod, hmod, ← Int.mul_emod, ← Int.sub_emod, ← hid]
  exact Int.emod_eq_zero_of_dvd hsq

private noncomputable def newton6 (d : U256) : U256 :=
  let i0 := (Bytes.toU256 [3] * d).xor (Bytes.toU256 [2])
  let i1 := (Bytes.toU256 [2] - d * i0) * i0
  let i2 := (Bytes.toU256 [2] - d * i1) * i1
  let i3 := (Bytes.toU256 [2] - d * i2) * i2
  let i4 := (Bytes.toU256 [2] - d * i3) * i3
  let i5 := (Bytes.toU256 [2] - d * i4) * i4
  (Bytes.toU256 [2] - d * i5) * i5

private theorem mul_newton6_eq_one (d : U256) (hodd : d.toNat % 2 = 1) :
    (d.toNat * (newton6 d).toNat) % 2 ^ 256 = 1 := by
  have h4 := hensel_base d hodd
  have h8 := hensel_step (m := 4) (by decide) d _ h4
  have h16 := hensel_step (m := 8) (by decide) d _ h8
  have h32 := hensel_step (m := 16) (by decide) d _ h16
  have h64 := hensel_step (m := 32) (by decide) d _ h32
  have h128 := hensel_step (m := 64) (by decide) d _ h64
  have h256 := hensel_step (m := 128) (by decide) d _ h128
  change ((2 ^ 256 : Nat) : Int) ∣ (1 - (d.toNat : Int) * ((newton6 d).toNat : Int)) at h256
  have hmod0 : (1 - (d.toNat : Int) * ((newton6 d).toNat : Int)) % (2 ^ 256 : Int) = 0 :=
    Int.emod_eq_zero_of_dvd h256
  have he : ((d.toNat * (newton6 d).toNat : Nat) : Int) % (2 ^ 256 : Int) = 1 := by
    omega
  exact Int.ofNat.inj he

private theorem dvd_mod_of_dvd_both {x y k : Nat} (hkx : k ∣ x) (hky : k ∣ y) : k ∣ (x % y) := by
  obtain ⟨a, rfl⟩ := hkx
  obtain ⟨b, rfl⟩ := hky
  rw [Nat.mul_mod_mul_left]
  exact dvd_mul_right _ _

private theorem mulDiv_word_formula (a b d : U256) (hd : d ≠ 0)
    (hlt : a.toNat * b.toNat / 2 ^ 256 < d.toNat) :
    let p0 := a * b
    let p1 := U256.mulmod a b maxU256 - p0 - (U256.mulmod a b maxU256).ltCheck p0
    let rem := U256.mulmod a b d
    let p1' := p1 - rem.gtCheck p0
    let p0' := p0 - rem
    let twos := (Bytes.toU256 [] - d).and d
    let inv2 := (Bytes.toU256 [] - twos) / twos + Bytes.toU256 [1]
    let num := (p0' / twos).or (p1' * inv2)
    let inv := newton6 (d / twos)
    (num * inv).toNat = a.toNat * b.toNat / d.toNat := by
  intro p0 p1 rem p1' p0' twos inv2 num inv
  have hsub := sub512_rem a b d hd hlt
  change p1'.toNat * 2 ^ 256 + p0'.toNat = d.toNat * (a.toNat * b.toNat / d.toNat) at hsub
  have hdnat : d.toNat ≠ 0 := fun h => hd (U256.toNat_inj _ _ (by rw [h]; rfl))
  obtain ⟨k, hk256, hk, hlow⟩ := lowest_set_bit_exists hdnat (U256.toNat_lt d)
  have htwos : twos.toNat = 2 ^ k := by
    change ((0 - d) &&& d).toNat = 2 ^ k
    rw [U256.and_comm]
    exact toNat_and_zero_sub hk256 hk hlow
  have htwos_ne : twos ≠ 0 := by
    intro hz
    rw [hz, show (0 : U256).toNat = 0 from rfl] at htwos
    exact Nat.ne_zero_of_lt (Nat.two_pow_pos k) htwos.symm
  have hd_dvd : 2 ^ k ∣ d.toNat := dvd_two_pow_of_low_zero hlow
  have h256_dvd : 2 ^ k ∣ 2 ^ 256 := Nat.pow_dvd_pow 2 (by omega)
  set q := a.toNat * b.toNat / d.toNat
  have hq_lt : q < 2 ^ 256 := by
    rw [Nat.div_lt_iff_lt_mul (U256.toNat_pos hd)]
    have hlt' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 256)).mp hlt
    rw [Nat.mul_comm _ d.toNat]
    exact hlt'
  have hp0'_dvd : 2 ^ k ∣ p0'.toNat := by
    have : p0'.toNat = d.toNat * q - p1'.toNat * 2 ^ 256 := by rw [← hsub]; omega
    rw [this]
    exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd hd_dvd q) (Nat.dvd_mul_left_of_dvd h256_dvd _)
  have hdiv_d : (d / twos).toNat = d.toNat / 2 ^ k := by rw [U256.toNat_div htwos_ne, htwos]
  have hodd : (d / twos).toNat % 2 = 1 := by
    rw [hdiv_d]
    exact div_two_pow_odd_of_testBit hk
  have hdiv_p0 : (p0' / twos).toNat = p0'.toNat / 2 ^ k := by
    rw [U256.toNat_div htwos_ne, htwos]
  have hinv2_mul : (p1' * inv2).toNat = (p1'.toNat * 2 ^ (256 - k)) % 2 ^ 256 := by
    dsimp only [inv2]
    rw [U256.toNat_mul, Nat.lowBits_eq]
    by_cases hk0 : k = 0
    · subst hk0
      have htw1 : twos = 1 := U256.toNat_inj _ _ (by rw [htwos]; decide)
      have hinv0 : ((Bytes.toU256 [] - twos) / twos + Bytes.toU256 [1]).toNat = 0 := by
        rw [htw1]; decide
      rw [hinv0, Nat.mul_zero, Nat.zero_mod, Nat.sub_zero, Nat.mul_mod_left]
    · have h0tw : (Bytes.toU256 [] - twos).toNat = 2 ^ 256 - 2 ^ k := by
        rw [toNat_sub_eq_wrap, show (Bytes.toU256 []).toNat = 0 by decide, htwos]
        have hz : ¬ 2 ^ k ≤ 0 := Nat.not_le_of_lt (Nat.two_pow_pos k)
        rw [ite_eq_right hz, Nat.add_zero]
      have hsub_pow : 2 ^ 256 - 2 ^ k = (2 ^ (256 - k) - 1) * 2 ^ k := by
        rw [Nat.sub_mul, Nat.one_mul, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hdiv2 : ((Bytes.toU256 [] - twos) / twos).toNat = 2 ^ (256 - k) - 1 := by
        rw [U256.toNat_div htwos_ne, h0tw, htwos, hsub_pow, Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
      have h2m_lt : 2 ^ (256 - k) < 2 ^ 256 := Nat.pow_lt_pow_right (by omega) (by omega)
      have hinv2_eq : ((Bytes.toU256 [] - twos) / twos + Bytes.toU256 [1]).toNat = 2 ^ (256 - k) := by
        rw [toNat_add_lt, hdiv2, show (Bytes.toU256 [1]).toNat = 1 by decide]
        have hpos : 1 ≤ 2 ^ (256 - k) := Nat.two_pow_pos _
        rw [Nat.sub_add_cancel hpos, Nat.mod_eq_of_lt h2m_lt]
      rw [hinv2_eq]
  have hnum : num.toNat = ((d / twos).toNat * q) % 2 ^ 256 := by
    have heq_div : p1'.toNat * 2 ^ (256 - k) + p0'.toNat / 2 ^ k = (d / twos).toNat * q := by
      have hp1_mul : p1'.toNat * 2 ^ 256 = (p1'.toNat * 2 ^ (256 - k)) * 2 ^ k := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have h2p := Nat.two_pow_pos k
      obtain ⟨dp, hdp⟩ := hd_dvd
      obtain ⟨pp, hpp⟩ := hp0'_dvd
      have h1 : 2 ^ k * (p1'.toNat * 2 ^ (256 - k) + pp) = 2 ^ k * (dp * q) := by
        rw [Nat.mul_add, Nat.mul_comm (2 ^ k) (p1'.toNat * 2 ^ (256 - k)), ← hp1_mul, ← hpp,
          ← Nat.mul_assoc, ← hdp, hsub]
      have h2 := Nat.mul_left_cancel h2p h1
      rw [hdiv_d, hdp, Nat.mul_div_cancel_left _ h2p, hpp, Nat.mul_div_cancel_left _ h2p]
      exact h2
    dsimp only [num]
    have ha_lt : (p0' / twos).toNat < 2 ^ (256 - k) := by
      rw [hdiv_p0, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), ← Nat.pow_add,
        Nat.sub_add_cancel (by omega)]
      exact U256.toNat_lt p0'
    have hd_dvd_mul : 2 ^ (256 - k) ∣ (p1' * inv2).toNat := by
      rw [hinv2_mul]
      by_cases hk0 : k = 0
      · subst hk0; rw [Nat.sub_zero, Nat.mul_mod_left]; exact dvd_zero _
      · exact dvd_mod_of_dvd_both (dvd_mul_left _ _) (Nat.pow_dvd_pow 2 (by omega))
    have hlt_or : p0'.toNat / 2 ^ k + (p1'.toNat * 2 ^ (256 - k)) % 2 ^ 256 < 2 ^ 256 := by
      rw [← hdiv_p0, ← hinv2_mul]
      obtain ⟨c, hc⟩ := hd_dvd_mul
      have hpow_dvd : 2 ^ (256 - k) * 2 ^ k = 2 ^ 256 := by
        rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      have hlt256 := U256.toNat_lt (p1' * inv2)
      have hc_lt : c < 2 ^ k := by
        by_contra hge
        have : 2 ^ 256 ≤ (p1' * inv2).toNat := by
          rw [hc, ← hpow_dvd]; exact Nat.mul_le_mul_left _ (by omega)
        omega
      rw [hc, ← hpow_dvd]
      nlinarith only [ha_lt, hc_lt]
    rw [toNat_or_disjoint ha_lt hd_dvd_mul, hdiv_p0, hinv2_mul, ← Nat.mod_eq_of_lt hlt_or,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm, heq_div]
  rw [U256.toNat_mul, Nat.lowBits_eq, hnum, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm q _,
    ← Nat.mul_assoc, Nat.mul_mod ((d / twos).toNat * inv.toNat) q, mul_newton6_eq_one _ hodd,
    Nat.one_mul, Nat.mod_mod_of_dvd _ (dvd_refl _), Nat.mod_eq_of_lt hq_lt]

private theorem mulDiv_e6_formula (x y : U256)
    (hlt : x.toNat * y.toNat / 2 ^ 256 < 1000000) :
    let p0 := x * y
    let p1 := U256.mulmod x y maxU256 - p0 - (U256.mulmod x y maxU256).ltCheck p0
    let rem := U256.mulmod x y e6W
    let p1' := p1 - rem.gtCheck p0
    let p0' := p0 - rem
    ((U256.or (p0' >>> (Bytes.toU256 [6]).toNat) (p1' <<< (Bytes.toU256 [250]).toNat)) *
        inv15625W).toNat = x.toNat * y.toNat / 1000000 := by
  intro p0 p1 rem p1' p0'
  have hsub := sub512_rem x y e6W e6W_ne_zero (by rw [e6W_toNat]; exact hlt)
  change p1'.toNat * 2 ^ 256 + p0'.toNat = e6W.toNat * (x.toNat * y.toNat / e6W.toNat) at hsub
  rw [e6W_toNat] at hsub
  set q := x.toNat * y.toNat / 1000000
  have hq_lt : q < 2 ^ 256 := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 1000000)]
    have hlt' := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 256)).mp hlt
    omega
  have hp0'_dvd : 64 ∣ p0'.toNat := by
    have : p0'.toNat = 1000000 * q - p1'.toNat * 2 ^ 256 := by rw [← hsub]; omega
    rw [this]
    exact Nat.dvd_sub (Nat.dvd_mul_right_of_dvd (by decide : 64 ∣ 1000000) q)
      (Nat.dvd_mul_left_of_dvd (by decide : 64 ∣ 2 ^ 256) _)
  have hsh6 : (p0' >>> (Bytes.toU256 [6]).toNat).toNat = p0'.toNat / 64 := by
    rw [U256.toNat_shiftRight, show (Bytes.toU256 [6]).toNat = 6 by decide, Nat.shiftRight_eq_div_pow]
  have hsh250 : (p1' <<< (Bytes.toU256 [250]).toNat).toNat = (p1'.toNat * 2 ^ 250) % 2 ^ 256 := by
    rw [U256.toNat_shiftLeft, show (Bytes.toU256 [250]).toNat = 250 by decide, Nat.shiftLeft_eq]
  have heq_div : p1'.toNat * 2 ^ 250 + p0'.toNat / 64 = 15625 * q := by
    obtain ⟨pp, hpp⟩ := hp0'_dvd
    have h1 : 64 * (p1'.toNat * 2 ^ 250 + pp) = 64 * (15625 * q) := by
      rw [Nat.mul_add, show 64 * (p1'.toNat * 2 ^ 250) = p1'.toNat * 2 ^ 256 by ring, ← hpp,
        show 64 * (15625 * q) = 1000000 * q by ring, hsub]
    have h2 := Nat.mul_left_cancel (by decide : 0 < 64) h1
    rw [hpp, Nat.mul_div_cancel_left _ (by decide : 0 < 64)]
    exact h2
  have ha1 : (p0' >>> (Bytes.toU256 [6]).toNat).toNat < 2 ^ 250 := by
    rw [hsh6, Nat.div_lt_iff_lt_mul (by decide : 0 < 64)]
    have := U256.toNat_lt p0'
    omega
  have hd1 : 2 ^ 250 ∣ (p1' <<< (Bytes.toU256 [250]).toNat).toNat := by
    rw [hsh250]
    exact dvd_mod_of_dvd_both (dvd_mul_left _ _) (by decide : 2 ^ 250 ∣ 2 ^ 256)
  have hlt_or : (p0' >>> (Bytes.toU256 [6]).toNat).toNat + (p1' <<< (Bytes.toU256 [250]).toNat).toNat < 2 ^ 256 := by
    obtain ⟨c, hc⟩ := hd1
    have hlt256 := U256.toNat_lt (p1' <<< (Bytes.toU256 [250]).toNat)
    have hc_lt : c < 64 := by
      by_contra hge
      have : 2 ^ 256 ≤ 2 ^ 250 * c := by nlinarith only [hge]
      omega
    rw [hc]
    nlinarith only [ha1, hc_lt]
  have hnum : (U256.or (p0' >>> (Bytes.toU256 [6]).toNat) (p1' <<< (Bytes.toU256 [250]).toNat)).toNat =
      (15625 * q) % 2 ^ 256 := by
    rw [toNat_or_disjoint ha1 hd1, ← Nat.mod_eq_of_lt hlt_or, hsh6, hsh250,
      Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_comm, heq_div]
  rw [U256.toNat_mul, Nat.lowBits_eq, hnum, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_comm q _,
    ← Nat.mul_assoc, Nat.mul_mod (15625 * inv15625W.toNat) q,
    show (15625 * inv15625W.toNat) % 2 ^ 256 = 1 by
      rw [← show (Nat.toU256 15625).toNat = 15625 by decide, ← Nat.lowBits_eq, ← U256.toNat_mul]
      exact mul_inv15625W,
    Nat.one_mul, Nat.mod_mod_of_dvd _ (dvd_refl _), Nat.mod_eq_of_lt hq_lt]

/-! ### Bytecode walks for `c191`, `c177`, `c187`, `c182` -/

private theorem mulDiv_eq_of_hi {x y d : U256} (hd : d ≠ 0)
    (hlt : x.toNat * y.toNat / 2 ^ 256 < d.toNat) :
    mulDiv x.toNat y.toNat d.toNat = some (x.toNat * y.toNat / d.toNat) := by
  have hdnat : d.toNat ≠ 0 := fun h => hd (U256.toNat_inj _ _ (by rw [h]; rfl))
  have hq : x.toNat * y.toNat / d.toNat < 2 ^ 256 := by
    rw [Nat.div_lt_iff_lt_mul (U256.toNat_pos hd), Nat.mul_comm (2 ^ 256) d.toNat]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 256)).mp hlt
  exact mulDiv_of_cond hdnat hq

private theorem mulDiv_fast_of_p1_zero {x y d : U256} (hd : d ≠ 0)
    (hzf : (U256.mulmod x y maxU256 - x * y).eqCheck ((U256.mulmod x y maxU256).ltCheck (x * y)) ≠ 0) :
    mulDiv x.toNat y.toNat d.toNat = some (x * y / d).toNat := by
  have hp1_0 : U256.mulmod x y maxU256 - x * y - (U256.mulmod x y maxU256).ltCheck (x * y) = 0 :=
    U256.sub_eq_zero_iff'.mpr (U256.eqCheck_ne_zero_iff.mp hzf)
  have hdiv0 : x.toNat * y.toNat / 2 ^ 256 = 0 := by rw [← mul512_hi x y, hp1_0]; rfl
  have hfit : x.toNat * y.toNat < 2 ^ 256 := by
    have := Nat.div_add_mod (x.toNat * y.toNat) (2 ^ 256)
    have := Nat.mod_lt (x.toNat * y.toNat) (Nat.two_pow_pos 256)
    omega
  have hdnat : d.toNat ≠ 0 := fun h => hd (U256.toNat_inj _ _ (by rw [h]; rfl))
  rw [mulDiv_of_cond hdnat (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hfit),
    U256.toNat_div hd, U256.toNat_mul, Nat.lowBits_eq, Nat.mod_eq_of_lt hfit]

theorem c191_spec : c191Spec := by
  intro nd endN P x y z retA rest mem _ hs hst hm
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5943_c191] at hs
  step_cps_all
  refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
  rw [maxU256_def] at hst
  step_cps_all
  try norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have hlt : x.toNat * y.toNat / 2 ^ 256 < z.toNat := by
      have hgt0 := U256.eqCheck_eq_zero_iff.mp hz
      have := U256.gtCheck_ne_zero_iff.mp hgt0
      rw [U256.lt_iff_toNat_lt_toNat, mul512_hi] at this
      exact this
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, show (0 : U256).toNat = 0 from rfl] at hlt
      omega
    dsimp only [t_5981_c191] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_5986_c191] at hs
      step_cps_all
      refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      rw [mulDiv_eq_of_hi hz0 hlt]
      exact congrArg some (mulDiv_word_formula x y z hz0 hlt).symm
    · intro nx hzf hs hc hst hm
      dsimp only [t_59da_c191] at hs
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      exact mulDiv_fast_of_p1_zero hz0 hzf
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem c177_spec : c177Spec := by
  intro nd endN P x y retA rest mem _ hs hst hm
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_5785_c177] at hs
  step_cps_all
  refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
  rw [maxU256_def] at hst
  step_cps_all
  rw [e6W_def] at hst
  try norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have hlt : x.toNat * y.toNat / 2 ^ 256 < 1000000 := by
      have hgt0 := U256.eqCheck_eq_zero_iff.mp hz
      have := U256.gtCheck_ne_zero_iff.mp hgt0
      rw [U256.lt_iff_toNat_lt_toNat, mul512_hi, e6W_toNat] at this
      exact this
    dsimp only [t_57c5_c177] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_57ca_c177] at hs
      step_cps_all
      refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
      step_cps_all
      rw [e6W_def, inv15625W_def] at hst
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      rw [← e6W_toNat, mulDiv_eq_of_hi e6W_ne_zero (by rw [e6W_toNat]; exact hlt), e6W_toNat]
      exact congrArg some (mulDiv_e6_formula x y hlt).symm
    · intro nx hzf hs hc hst hm
      dsimp only [t_5804_c177] at hs
      step_cps_all
      rw [e6W_def] at hst
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      rw [← e6W_toNat]
      exact mulDiv_fast_of_p1_zero e6W_ne_zero hzf
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem c187_spec : c187Spec := by
  intro nd endN P x y retA rest mem _ hs hst hm
  have hc : nd.start.context = nd.start.context := rfl
  dsimp only [t_588a_c187] at hs
  step_cps_all
  refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
  rw [shiftLeft_q96, maxU256_def, q96W_def] at hst
  step_cps_all
  try norm_stack hst
  apply cps_branch hs hc hst hm
  · intro nx hz hs hc hst hm
    have hlt : x.toNat * q96W.toNat / 2 ^ 256 < y.toNat := by
      have hgt0 := U256.eqCheck_eq_zero_iff.mp hz
      have := U256.gtCheck_ne_zero_iff.mp hgt0
      rw [U256.lt_iff_toNat_lt_toNat, mul512_hi] at this
      exact this
    have hy0 : y ≠ 0 := by
      intro h
      rw [h, show (0 : U256).toNat = 0 from rfl] at hlt
      omega
    dsimp only [t_58d6_c187] at hs
    step_cps_all
    apply cps_branch hs hc hst hm
    · intro nx _ hs hc hst hm
      dsimp only [t_58db_c187] at hs
      step_cps_all
      refine cps_ternary (by decide) rfl hs hc hst hm fun nx hs hc hst hm => ?_
      rw [q96W_def] at hst
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      rw [← q96W_toNat, mulDiv_eq_of_hi hy0 hlt]
      exact congrArg some (mulDiv_word_formula x q96W y hy0 hlt).symm
    · intro nx hzf hs hc hst hm
      dsimp only [t_593c_c187] at hs
      step_cps_all
      try norm_stack hst
      apply cps_ret hs hst hm
      intro mid _ _ hst' hm'
      refine ⟨_, ?_, hst', hm'⟩
      dsimp only
      rw [← q96W_toNat]
      exact mulDiv_fast_of_p1_zero hy0 hzf
  · intro nx _ hs _ _ _
    exact spineSeg_noSStore_alwaysHalts (by decide +kernel) (by decide) hs

theorem c182_spec : c182Spec := c182_of_c191 c191_spec

end Blanc.Lift.UniswapV4.PoolManager
