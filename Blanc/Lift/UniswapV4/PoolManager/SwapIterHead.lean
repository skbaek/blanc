import Blanc.Lift.UniswapV4.PoolManager.SwapIterAmounts

/-!
# Slice 3 (`swap`), the iteration: the clamp, the next tick's price and the target (`c91`–`c93`)

From `c91` (pc `0x4bc9`, after the bitmap search): `step.initialized` and `step.tickNext` are
stored, the tick is clamped to `[MIN_TICK, MAX_TICK]` (`c91`/`c92`), `getSqrtPriceAtTick` (`c164`)
gives `step.sqrtPriceNextX96`, and the target `getSqrtPriceTarget` is selected (`c93`); the run then
splits on the kind of the swap (`amountRemaining < 0`, an exact input).
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL Blanc.CL.SwapMath Blanc.CL.TickMath

/-! ### `getSqrtPriceTarget` on the bytes: the `xor`-select -/

theorem U256.eq_of_encode {x y : U256} (h : encode x = encode y) : x = y := by
  rw [← decode_encode x, h, decode_encode]

theorem U256.xor_xor_cancel (a b : U256) : (a.xor b).xor b = a :=
  U256.eq_of_encode (by rw [encode_xor, encode_xor, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero])

theorem U256.mul_one_bytes (a : U256) : a * Bytes.toU256 [1] = a :=
  U256.eq_of_encode (by rw [encode_mul, show encode (Bytes.toU256 [1]) = 1#256 by decide, BitVec.mul_one])

theorem U256.mul_zero_bytes (a : U256) : a * Bytes.toU256 [] = Bytes.toU256 [] :=
  U256.eq_of_encode (by rw [encode_mul, show encode (Bytes.toU256 []) = 0#256 by decide, BitVec.mul_zero])

theorem U256.zero_xor_bytes (b : U256) : (Bytes.toU256 []).xor b = b :=
  U256.eq_of_encode (by rw [encode_xor, show encode (Bytes.toU256 []) = 0#256 by decide, BitVec.zero_xor])

theorem ltCheck_eq (a b : U256) : a.ltCheck b = if a.toNat < b.toNat then Bytes.toU256 [1] else Bytes.toU256 [] := by
  by_cases h : a.toNat < b.toNat
  · rw [if_pos h]
    unfold U256.ltCheck
    rw [if_pos (U256.lt_iff_toNat_lt_toNat.mpr h)]
    rfl
  · rw [if_neg h]
    exact U256.ltCheck_eq_zero_iff.mpr (fun h' => h (U256.lt_iff_toNat_lt_toNat.mp h'))

theorem zflag_eq (x : U256) : (x.eqCheck 0).and (Bytes.toU256 [1]) =
    if x = 0 then Bytes.toU256 [1] else Bytes.toU256 [] := by
  by_cases h : x = 0
  · rw [if_pos h]
    unfold U256.eqCheck
    rw [if_pos h]
    decide
  · rw [if_neg h, U256.eqCheck_eq_zero_iff.mpr h]
    decide

/-- **The target select** `xor(b, mul(xor(a, b), xor(lt(a, b), zf)))` is `getSqrtPriceTarget`. -/
theorem target_sel (a b x : U256) (zf : Bool) (hzf : x = 0 ↔ zf = true) :
    (((a.xor b) * ((a.ltCheck b).xor ((x.eqCheck 0).and (Bytes.toU256 [1])))).xor b) =
      if (decide (a.toNat < b.toNat) != zf) then a else b := by
  rw [zflag_eq, ltCheck_eq]
  cases zf <;> by_cases h : a.toNat < b.toNat
  · have hx : x ≠ 0 := fun h' => absurd (hzf.mp h') (by decide)
    rw [if_neg hx, if_pos h, if_pos (by simp only [h, decide_true, Bool.bne_false]),
      show (Bytes.toU256 [1]).xor (Bytes.toU256 []) = Bytes.toU256 [1] by decide, U256.mul_one_bytes,
      U256.xor_xor_cancel]
  · have hx : x ≠ 0 := fun h' => absurd (hzf.mp h') (by decide)
    rw [if_neg hx, if_neg h, if_neg (by simp only [h, decide_false, Bool.bne_false]; decide),
      show (Bytes.toU256 []).xor (Bytes.toU256 []) = Bytes.toU256 [] by decide, U256.mul_zero_bytes,
      U256.zero_xor_bytes]
  · have hx : x = 0 := hzf.mpr rfl
    rw [if_pos hx, if_pos h, if_neg (by simp only [h, decide_true, bne_self_eq_false]; decide),
      show (Bytes.toU256 [1]).xor (Bytes.toU256 [1]) = Bytes.toU256 [] by decide, U256.mul_zero_bytes,
      U256.zero_xor_bytes]
  · have hx : x = 0 := hzf.mpr rfl
    rw [if_pos hx, if_neg h, if_pos (by simp only [h, decide_false, Bool.bne_true, Bool.not_false]),
      show (Bytes.toU256 []).xor (Bytes.toU256 [1]) = Bytes.toU256 [1] by decide, U256.mul_one_bytes,
      U256.xor_xor_cancel]

/-- **`c93`: the next tick's price and the target**, up to the split on the kind of the swap. -/
theorem seg93 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256} {mv : MemView}
    {tn : Int} {zf : Bool} {lim p Lq : Nat}
    (hs : SFunc.RunSpine cert nd t_4bf2_c93 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = s9 :: Bytes.toU256 [96] :: Bytes.toU256 [1] :: Bytes.toU256 [64] ::
        q128W :: s11 :: s5 :: s8 :: s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 ::
        s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (L : IterLayout s2 s9 s11) (hM : MemHas M s2 s9 s11 mv)
    (htn : mv.tn.toInt = tn) (htn1 : -887272 ≤ tn) (htn2 : tn ≤ 887272)
    (hzf : s8 = 0 ↔ zf = true) (hlim : mv.limit.toNat % 2 ^ 160 = lim)
    (hprice : mv.price.toNat = p) (hp : p < 2 ^ 160) (hliq : mv.liq.toNat = Lq) (hLq : Lq < 2 ^ 128)
    (k : ∀ nx (M' : Memory) (pN T : U256), (s0.toInt < 0 ∨ ¬ s0.toInt < 0) →
      SFunc.RunSpine cert nx (if s0.toInt < 0 then t_4c89_c93 else t_507f_c93) endN →
      nx.start.context = ctx →
      nx.start.state.stack = mv.price :: s9 :: (mv.price.ltCheck T).eqCheck 0 :: T :: s5 :: mv.liq ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W →
      MemHas M' s2 s9 s11 { mv with pNext := pN } →
      getSqrtPriceAtTick tn = some pN.toNat → pN.toNat < 2 ^ 160 →
      T.toNat = getSqrtPriceTarget zf pN.toNat lim → T.toNat < 2 ^ 160 →
      SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  have hA := L.addrs
  have L0 := L
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := L
  dsimp only [t_4bf2_c93] at hs
  step_w_all
  rd
  refine cpsW_call1 c164_rule trivial nw_ok rfl hs hc hst hm hw ?_
  intro nx r hr hs hc hst hm hw
  rw [toInt_sx2, Int.bmod_bmod, htn,
    bmod_eq_self (x := tn) (k := 24) (by decide) (by norm_num only; omega) (by norm_num only; omega)] at hr
  have hrlt : r.toNat < 2 ^ 160 := by
    unfold getSqrtPriceAtTick at hr
    rw [if_pos ⟨htn1, htn2⟩] at hr
    rw [← Option.some.inj hr]
    exact sqrtPriceAtTick_lt_two_pow_160 htn1 htn2
  try dsimp only [t_4c17_c93] at hs
  step_w_all
  rd
  try norm_stack hst
  have er : r.and mask160W = r := and_mask160_of_lt hrlt
  have ep : mv.price.and mask160W = mv.price := and_mask160_of_lt (by omega)
  have el : mv.liq.and q128W = mv.liq := and_mask128_of_lt (by omega)
  rw [er, ep, el, target_sel r (mv.limit.and mask160W) s8 zf hzf] at hst
  try rw [er] at hm
  have hTlt : (if (decide (r.toNat < (mv.limit.and mask160W).toNat) != zf) then r
      else mv.limit.and mask160W).toNat < 2 ^ 160 := by
    split
    · exact hrlt
    · rw [toNat_and_mask160]; exact Nat.mod_lt _ (by decide)
  rw [and_mask160_of_lt hTlt] at hst
  have hM' := hM.write_pNext L0 r
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hneg : s0.toInt < 0 := by
      rw [eqCheck_zero_left] at hz
      by_contra hn
      rw [if_pos (U256.sltCheck_eq_zero_iff.mpr (by rw [toInt_zero]; exact hn))] at hz
      exact absurd hz (by decide)
    refine k nx _ r _ (Or.inl hneg) (by rw [if_pos hneg]; exact hs) hc hst hm hw hM' hr hrlt ?_ hTlt
    rw [apply_ite U256.toNat, toNat_and_mask160, hlim]
    rfl
  · intro nx hnz hs hc hst hm hw
    have hneg : ¬ s0.toInt < 0 := by
      intro hn; apply hnz
      rw [eqCheck_zero_left, if_neg (U256.sltCheck_ne_zero_iff.mpr (by rw [toInt_zero]; exact hn))]
    refine k nx _ r _ (Or.inr hneg) (by rw [if_neg hneg]; exact hs) hc hst hm hw hM' hr hrlt ?_ hTlt
    rw [apply_ite U256.toNat, toNat_and_mask160, hlim]
    rfl

abbrev maxTickW : U256 := Bytes.toU256 [13, 137, 232]

/-- **`c92`**: the clamp at `MAX_TICK`. -/
theorem seg92 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256} {mv : MemView} {x : Int}
    (hs : SFunc.RunSpine cert nd t_4bdf_c92 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = s9 :: Bytes.toU256 [96] :: Bytes.toU256 [1] :: Bytes.toU256 [64] ::
        q128W :: s11 :: s5 :: s8 :: s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 ::
        s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (L : IterLayout s2 s9 s11) (hM : MemHas M s2 s9 s11 mv)
    (hx : mv.tn.toInt = x) (hx1 : -887272 ≤ x) (hx2 : x < 2 ^ 23)
    (k : ∀ nx (M' : Memory) (TN : U256), SFunc.RunSpine cert nx t_4bf2_c93 endN →
      nx.start.context = ctx →
      nx.start.state.stack = s9 :: Bytes.toU256 [96] :: Bytes.toU256 [1] :: Bytes.toU256 [64] ::
        q128W :: s11 :: s5 :: s8 :: s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 ::
        s11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W →
      MemHas M' s2 s9 s11 { mv with tn := TN } →
      TN.toInt = (if 887272 ≤ x then 887272 else x) → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  have hA := L.addrs
  have L0 := L
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := L
  have hsx : (U256.signextend (Bytes.toU256 [2]) mv.tn).toInt = x := by
    rw [toInt_sx2, hx, bmod_eq_self (x := x) (k := 24) (by decide) (by norm_num only; omega)
      (by norm_num only; omega)]
  dsimp only [t_4bdf_c92] at hs
  step_w_all
  rd
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hlt : x < 887272 := by
      have h := U256.sltCheck_ne_zero_iff.mp (fun h => absurd hz (by rw [h]; decide))
      rw [hsx, show (Bytes.toU256 [13, 137, 232]).toInt = 887272 by decide] at h; exact h
    refine k nx M _ hs hc hst hm hw hM ?_
    rw [if_neg (by omega), hx]
  · intro nx hz hs hc hst hm hw
    have hge : 887272 ≤ x := by
      have h := U256.sltCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp hz)
      rw [hsx, show (Bytes.toU256 [13, 137, 232]).toInt = 887272 by decide] at h; omega
    try dsimp only [t_522a_c92] at hs
    step_w_all
    try rd
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[93]? = some t_4bf2_c93 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine k nx _ _ hs hc hst hm hw (hM.write_tn L0 _) ?_
    rw [if_pos hge]
    decide

/-- **`c91`/`c92`**: `step.initialized` and `step.tickNext` stored, the tick clamped to
`[MIN_TICK, MAX_TICK]`. -/
theorem segHead {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {initW tickW s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : U256} {rest : List U256} {mv : MemView}
    (hs : SFunc.RunSpine cert nd t_4bc9_c91 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack = initW :: tickW :: minTickW :: s9 :: Bytes.toU256 [96] ::
        Bytes.toU256 [1] :: Bytes.toU256 [64] :: q128W :: s11 :: s5 :: s8 ::
        s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 :: s11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (L : IterLayout s2 s9 s11) (hM : MemHas M s2 s9 s11 mv)
    (ht1 : -2 ^ 23 ≤ tickW.toInt) (ht2 : tickW.toInt < 2 ^ 23)
    (k : ∀ nx (M' : Memory) (TN : U256), SFunc.RunSpine cert nx t_4bf2_c93 endN →
      nx.start.context = ctx →
      nx.start.state.stack = s9 :: Bytes.toU256 [96] :: Bytes.toU256 [1] :: Bytes.toU256 [64] ::
        q128W :: s11 :: s5 :: s8 :: s0 :: s1 :: s2 :: s3 :: s4 :: s5 :: s6 :: s7 :: s8 :: s9 :: s10 ::
        s11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W →
      MemHas M' s2 s9 s11 { mv with init := (initW.eqCheck 0).eqCheck 0, tn := TN } →
      TN.toInt = (if tickW.toInt ≤ -887272 then -887272 else if 887272 ≤ tickW.toInt then 887272
        else tickW.toInt) → SpineSeg P Q nx endN) :
    SpineSeg P Q nd endN := by
  have hA := L.addrs
  have L0 := L
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := L
  have hsx : (U256.signextend (Bytes.toU256 [2]) tickW).toInt = tickW.toInt := by
    rw [toInt_sx2, bmod_eq_self (k := 24) (by decide) (by norm_num only; omega) (by norm_num only; omega)]
  dsimp only [t_4bc9_c91] at hs
  step_w_all
  rd
  have hM1 := (hM.write_init L0 ((initW.eqCheck 0).eqCheck 0)).write_tn L0
    (U256.signextend (Bytes.toU256 [2]) tickW)
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hgt : -887272 < tickW.toInt := by
      have h := U256.sgtCheck_ne_zero_iff.mp (U256.eqCheck_eq_zero_iff.mp hz)
      rw [hsx, show minTickW.toInt = -887272 by decide] at h; exact h
    refine seg92 hs hc hst hm hw L0 hM1 (x := tickW.toInt) hsx (by omega) ht2
      fun nx M' TN hs hc hst hm hw hM' hT => ?_
    refine k nx M' TN hs hc hst hm hw hM' ?_
    rw [hT, if_neg (show ¬ tickW.toInt ≤ -887272 by omega)]
  · intro nx hnz hs hc hst hm hw
    have hle : tickW.toInt ≤ -887272 := by
      have h := U256.sgtCheck_eq_zero_iff.mp (U256.eqCheck_ne_zero_iff.mp hnz)
      rw [hsx, show minTickW.toInt = -887272 by decide] at h; omega
    try dsimp only [t_5238_c91] at hs
    step_w_all
    try rd
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[92]? = some t_4bdf_c92 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    refine seg92 hs hc hst hm hw L0 (hM1.write_tn L0 _) (x := -887272)
      (by show minTickW.toInt = -887272; decide) (by decide) (by decide)
      fun nx M' TN hs hc hst hm hw hM' hT => ?_
    refine k nx M' TN hs hc hst hm hw hM' ?_
    rw [hT, if_pos hle]
    rfl

end Blanc.Lift.UniswapV4.PoolManager
