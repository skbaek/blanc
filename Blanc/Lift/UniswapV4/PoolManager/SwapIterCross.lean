import Blanc.Lift.UniswapV4.PoolManager.SwapIterRel

/-!
# Slice 3 (`swap`), the iteration: the end of the step (`c100` to the header `c190`)

From `c100` (pc `0x4d79`), after the credit: when the price reached the next tick's price and the
tick is initialised, `crossTick` (inlined, `c104`) writes words 1 and 2 of the record of
`tickNext` (`keccak(int24(tickNext), pool + 4) + 1, + 2`), reads its `liquidityNet` (`sar 128` of
word 0), negates it leftward and calls `addDelta` (`c161`); then the stored tick becomes
`tickNext − 1` leftward or `tickNext` (`c101`/`c102`). When the price moved without reaching it,
`getTickAtSqrtPrice` (`c158`) sets the tick. The run reaches the header through the back edge
`c103`.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL Blanc.CL.SwapMath Blanc.CL.TickMath Blanc.CL.SqrtPriceMath

variable [origin : SpineOrigin]

/-! ### The crossed tick's record: its key, its words, and the storage after the two stores -/

theorem keccak_two (M : Memory) (a b : U256) :
    keccakBytes (((M.write 0 a.toBytes).write 32 b.toBytes).read 0 (Bytes.toU256 [64]).toNat).1 =
      keccakTwoWords a b := by
  have h := keccak_scratch (m1 := M) (m2 := M.write (Bytes.toU256 []).toNat a.toBytes)
    (m3 := (M.write (Bytes.toU256 []).toNat a.toBytes).write (Bytes.toU256 [32]).toNat b.toBytes)
    (fun _ => rfl) (fun _ => rfl)
  rw [scratch0, scratch32] at h
  exact h

/-- The tick word the loop keeps (`int24(int24(tickNext))`) is the record's key word. -/
theorem sx2_sx2_eq {X : U256} {t : Int} (h : X.toInt = t) (h1 : -2 ^ 23 ≤ t) (h2 : t < 2 ^ 23) :
    U256.signextend (Bytes.toU256 [2]) (U256.signextend (Bytes.toU256 [2]) X) =
      U256.signextend 2 (wordOfInt t) := by
  apply U256.toInt_inj
  rw [toInt_sx2, toInt_sx2, h, show (2 : U256) = Bytes.toU256 [2] by decide, toInt_sx2,
    toInt_wordOfInt, bmod_eq_self (x := t) (k := 256) (by decide) (by norm_num only; omega)
      (by norm_num only; omega), Int.bmod_bmod]

theorem tickSlot_eq {X pSlot : U256} {t : Int} (h : X.toInt = t) (h1 : -2 ^ 23 ≤ t)
    (h2 : t < 2 ^ 23) :
    keccakTwoWords (U256.signextend (Bytes.toU256 [2]) (U256.signextend (Bytes.toU256 [2]) X))
      (pSlot + Bytes.toU256 [4]) = tickSlot pSlot (wordOfInt t) := by
  rw [sx2_sx2_eq h h1 h2, show Bytes.toU256 [4] = (4 : U256) by decide]
  rfl

theorem tickWord_zero (pSlot t : U256) : tickWord pSlot t 0 = tickSlot pSlot t := by
  change tickSlot pSlot t + 0 = tickSlot pSlot t
  exact U256.add_zero _

theorem tickWord_one (pSlot t : U256) : tickWord pSlot t 1 = tickSlot pSlot t + Bytes.toU256 [1] := by
  unfold tickWord; congr 1

theorem tickWord_two (pSlot t : U256) : tickWord pSlot t 2 = tickSlot pSlot t + Bytes.toU256 [2] := by
  unfold tickWord; congr 1

theorem toNat_sub_eq_subW (a b : U256) : (a - b).toNat = subW a.toNat b.toNat := by
  unfold subW wrapU
  rw [← encode_toNat, encode_sub, BitVec.toNat_sub, encode_toNat, encode_toNat]
  have ha := U256.toNat_lt a
  have hb := U256.toNat_lt b
  omega

theorem toInt_sar128_bounds (x : U256) :
    -2 ^ 127 ≤ (x.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt ∧
      (x.arithmeticShiftRight (Bytes.toU256 [128]).toNat).toInt < 2 ^ 127 := by
  rw [U256.toInt_arithmeticShiftRight, show (Bytes.toU256 [128]).toNat = 128 by decide,
    Int.shiftRight_eq_div_pow]
  have h1 := U256.toInt_lt x
  have h2 := U256.le_toInt x
  constructor <;> norm_num only <;> omega

/-- The storage after `crossTick`'s two stores holds the crossed record `info'` at `tn`, on the
words with a preimage in `S`. -/
theorem StorageRelOn.cross {S : List Bytes} {W W2 : Jaune.World} {a : Address} {pSlot : U256}
    {v : PoolView} {ticks : Int → TickInfo} {tn : Int} {info' : TickInfo}
    (hS : StorageRelOn S W a pSlot v ticks) (hX : CrossApart S pSlot tn)
    (hw1 : (sget W2 a (tickWord pSlot (wordOfInt tn) 1)).toNat = info'.feeGrowthOutside0)
    (hw2 : (sget W2 a (tickWord pSlot (wordOfInt tn) 2)).toNat = info'.feeGrowthOutside1)
    (hg : info'.liquidityGross = (ticks tn).liquidityGross)
    (hn : info'.liquidityNet = (ticks tn).liquidityNet)
    (hother : ∀ key, key ≠ tickWord pSlot (wordOfInt tn) 1 → key ≠ tickWord pSlot (wordOfInt tn) 2 →
      sget W2 a key = sget W a key) :
    StorageRelOn S W2 a pSlot v (fun t => if t = tn then info' else ticks t) := by
  have n1 : (1 : Fin 3) ≠ 0 := by decide
  have n2 : (2 : Fin 3) ≠ 0 := by decide
  have b1 : Bytes.toU256 [1] = Nat.toU256 1 := by decide
  have b2 : Bytes.toU256 [2] = Nat.toU256 2 := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w hw
    rw [← hS.bitmap w hw]
    unfold bitmapAt
    exact congrArg U256.toNat (hother _ (hX.bitmap 1 w n1 hw).symm (hX.bitmap 2 w n2 hw).symm)
  · rw [hother _ (by rw [b1]; exact (hX.fg 1 1 n1 (by decide) (by decide)).symm)
      (by rw [b1]; exact (hX.fg 2 1 n2 (by decide) (by decide)).symm)]
    exact hS.fg0
  · rw [hother _ (by rw [b2]; exact (hX.fg 1 2 n1 (by decide) (by decide)).symm)
      (by rw [b2]; exact (hX.fg 2 2 n2 (by decide) (by decide)).symm)]
    exact hS.fg1
  · intro t ht1 ht2 htS
    have hT := hS.ticks t ht1 ht2 htS
    by_cases ht : t = tn
    · subst ht
      rw [if_pos rfl]
      have e0 : sget W2 a (tickWord pSlot (wordOfInt t) 0) = sget W a (tickWord pSlot (wordOfInt t) 0) :=
        hother _ (tickWord_ne (by decide)) (tickWord_ne (by decide))
      exact ⟨by rw [e0, hg]; exact hT.gross, by rw [e0, hn]; exact hT.net, hw1, hw2⟩
    · rw [if_neg ht]
      have e : ∀ j : Fin 3, sget W2 a (tickWord pSlot (wordOfInt t) j) =
          sget W a (tickWord pSlot (wordOfInt t) j) := fun j =>
        hother _ (hX.ticks 1 j t ht1 ht2 htS ht).symm (hX.ticks 2 j t ht1 ht2 htS ht).symm
      exact ⟨by rw [e 0]; exact hT.gross, by rw [e 0]; exact hT.net, by rw [e 1]; exact hT.out0,
        by rw [e 2]; exact hT.out1⟩

/-- `c101`–`c103`: the stored tick after reaching the next tick's price, `int24(tickNext − 1)`
leftward and `tickNext` rightward, then the back edge to the header. -/
theorem seg101 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : U256} {rest : List U256} {mv : MemView}
    {zf : Bool} {tn : Int}
    (hs : SFunc.RunSpine cert nd t_4dc0_c101 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: f6 :: f7 :: f8 :: f9 :: f10 :: f11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (L : IterLayout f2 f9 f11) (hM : MemHas M f2 f9 f11 mv)
    (htn : mv.tn.toInt = tn) (htn1 : -887272 ≤ tn) (htn2 : tn ≤ 887272)
    (hzf : f8 = 0 ↔ zf = true)
    (k : ∀ nx (M' : Memory) (T' : U256),
      SFunc.RunSpine cert nx t_4ad3_c190 endN → nx.start.context = ctx →
      nx.start.state.stack = f3 :: f1 :: f2 :: f4 :: f0 :: f5 :: f6 :: f7 :: f8 :: f9 :: f10 :: f11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W →
      MemHas M' f2 f9 f11 { mv with tick := T' } →
      wrapI 24 T'.toNat = (if zf then wrapI 24 (tn - 1) else tn) →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  have hA := L.addrs
  have L0 := L
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := L
  try dsimp only [t_4dc0_c101] at hs
  step_w_all
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hz' : zf = true := hzf.mp hz
    try dsimp only [t_4dc6_c101] at hs
    step_w_all
    try simp only [hA.a11_32, hA.a9_32, hM.tn] at hm
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[190]? = some t_4ad3_c190 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    norm_stack hst
    refine k nx _ _ hs hc hst hm hw (hM.write_tick L0 _) ?_
    rw [if_pos hz', wrapI24_sx2, toInt_sx2, Int.bmod_bmod, U256.toInt_add, toInt_sx2, htn,
      show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255,
        255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]).toInt = -1
        by decide, bmod_eq_self (x := tn) (k := 24) (by decide) (by norm_num only; omega)
        (by norm_num only; omega),
      bmod_eq_self (x := tn + -1) (k := 256) (by decide) (by norm_num only; omega)
        (by norm_num only; omega),
      wrapI_eq_bmod (by decide)]
    congr 1
  · intro nx hnz hs hc hst hm hw
    have hz' : zf = false := by
      cases h : zf
      · rfl
      · exact absurd (hzf.mpr h) hnz
    try dsimp only [t_4e03_c101] at hs
    step_w_all
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[102]? = some t_4df3_c102 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    step_w_all
    try simp only [hA.a11_32, hA.a9_32, hM.tn] at hm
    apply cpsW_jump hs hc hst hm hw
    intro nx g hg hs hc hst hm hw
    rw [show cert.prog[190]? = some t_4ad3_c190 from rfl] at hg
    obtain ⟨rfl⟩ := Option.some.inj hg
    norm_stack hst
    refine k nx _ _ hs hc hst hm hw (hM.write_tick L0 _) ?_
    rw [hz', wrapI24_sx2, toInt_sx2, Int.bmod_bmod, htn,
      bmod_eq_self (x := tn) (k := 24) (by decide) (by norm_num only; omega) (by norm_num only; omega)]
    rfl

theorem seg100 {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}
    {P Q : Frame.Run.Node → Prop} {ctx : CallContext} {M : Memory} {W : Jaune.World}
    {lq f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 : U256} {rest : List U256} {mv : MemView}
    {v : PoolView} {zf : Bool} {tn : Int} {init : Bool} {pNext start : Nat} {base : SwapState}
    {S : List Bytes}
    (hs : SFunc.RunSpine cert nd t_4d79_c100 endN) (hc : nd.start.context = ctx)
    (hst : nd.start.state.stack =
      lq :: f0 :: f1 :: f2 :: f3 :: f4 :: f5 :: f6 :: f7 :: f8 :: f9 :: f10 :: f11 :: rest)
    (hm : nd.start.state.memory.ByteEq M) (hw : nd.start.state.world = W)
    (L : IterLayout f2 f9 f11) (hM : MemHas M f2 f9 f11 mv)
    (hprice : mv.price.toNat = base.sqrtPrice) (hpriceLt : base.sqrtPrice < 2 ^ 160)
    (hpNext : mv.pNext.toNat = pNext) (hpNextLt : pNext < 2 ^ 160)
    (hstart : mv.start.toNat = start) (hstartLt : start < 2 ^ 160)
    (hinit : mv.init ≠ 0 ↔ init = true)
    (htn : mv.tn.toInt = tn) (htn1 : -887272 ≤ tn) (htn2 : tn ≤ 887272)
    (hfg : mv.fg.toNat = base.feeGrowth) (htick : wrapI 24 mv.tick.toNat = base.tick)
    (hliq : mv.liq.toNat = base.liquidity) (hliqLt : base.liquidity < 2 ^ 128)
    (hzf : f8 = 0 ↔ zf = true)
    (hS : StorageRelOn S W ctx.recipient f10 v base.ticks) (hAp : PoolHashes S f10)
    (hInT : base.sqrtPrice = pNext → init = true → tickPreAt f10 tn ∈ S)
    (h158 : c158Spec)
    (hP : base.sqrtPrice = pNext → init = true → ∀ w, IsSStoreNode w →
      (SStoreKey w = tickWord f10 (wordOfInt tn) 1 ∨
        SStoreKey w = tickWord f10 (wordOfInt tn) 2) → P w)
    (k : ∀ nx (M' : Memory) (W' : Jaune.World) (s' : SwapState) (T' Lq : U256),
      SFunc.RunSpine cert nx t_4ad3_c190 endN → nx.start.context = ctx →
      nx.start.state.stack = f3 :: f1 :: f2 :: f4 :: f0 :: f5 :: f6 :: f7 :: f8 :: f9 :: f10 :: f11 :: rest →
      nx.start.state.memory.ByteEq M' → nx.start.state.world = W' →
      stepTail v zf tn init pNext start base = some s' →
      MemHas M' f2 f9 f11 { mv with tick := T', liq := Lq } →
      wrapI 24 T'.toNat = s'.tick → Lq.toNat = s'.liquidity → s'.liquidity < 2 ^ 128 →
      StorageRelOn S W' ctx.recipient f10 v s'.ticks →
      WorldStep (base.sqrtPrice = pNext ∧ init = true) ctx.recipient
        [tickWord f10 (wordOfInt tn) 1, tickWord f10 (wordOfInt tn) 2] W W' →
      SpineSegAt P Q nx endN) :
    SpineSegAt P Q nd endN := by
  have hA := L.addrs
  have L0 := L
  obtain ⟨l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := L
  try dsimp only [t_4d79_c100] at hs
  step_w_all
  rd
  have ep : mv.price.and mask160W = mv.price := and_mask160_of_lt (by rw [hprice]; exact hpriceLt)
  have en : mv.pNext.and mask160W = mv.pNext := and_mask160_of_lt (by omega)
  rw [ep, en] at hst
  apply cpsW_branch hs hc hst hm hw
  · intro nx hz hs hc hst hm hw
    have hpe : mv.price = mv.pNext := eqCheck_zero_eqCheck.mp hz
    have hpeq : base.sqrtPrice = pNext := by rw [← hprice, ← hpNext, hpe]
    try dsimp only [t_4db6_c100] at hs
    step_w_all
    rd
    apply cpsW_branch hs hc hst hm hw
    · intro nx hz0 hs hc hst hm hw
      have hi : init = false := by
        cases h : init
        · rfl
        · exact absurd hz0 (hinit.mpr h)
      refine seg101 hs hc hst hm hw L0 hM htn htn1 htn2 hzf fun nx M' T' hs hc hst hm hw hM' hT' => ?_
      refine k nx M' W { base with tick := if zf then wrapI 24 (tn - 1) else tn } T' mv.liq hs hc hst
        hm hw ?_ hM' hT' hliq hliqLt hS ⟨WorldKeeps.refl _ _ _, fun _ => rfl⟩
      unfold stepTail
      rw [if_pos hpeq, hi]
      rfl
    · intro nx hnz0 hs hc hst hm hw
      have hi : init = true := hinit.mp hnz0
      try dsimp only [t_4e10_c100] at hs
      step_w_all
      apply cpsW_branch hs hc hst hm hw
      · intro nx hz8 hs hc hst hm hw
        have hz' : zf = true := hzf.mp hz8
        try dsimp only [t_4e16_c100] at hs
        step_w_all
        try rd
        try norm_stack hst
        have htn24a : -2 ^ 23 ≤ tn := by omega
        have htn24b : tn < 2 ^ 23 := by omega
        rw [keccak_two, tickSlot_eq htn htn24a htn24b, ← tickWord_one] at hst
        have hX := hAp.cross (hInT hpeq hi) htn24a htn24b
        have k21 : tickWord f10 (wordOfInt tn) 2 ≠ tickWord f10 (wordOfInt tn) 1 :=
          tickWord_ne (by decide)
        have k01 : tickSlot f10 (wordOfInt tn) ≠ tickWord f10 (wordOfInt tn) 1 := by
          rw [← tickWord_zero]; exact tickWord_ne (by decide)
        have k02 : tickSlot f10 (wordOfInt tn) ≠ tickWord f10 (wordOfInt tn) 2 := by
          rw [← tickWord_zero]; exact tickWord_ne (by decide)
        refine cpsW_sstore hs hc hst hm hw
          (fun h => hP hpeq hi _ h (Or.inl (by unfold SStoreKey; rw [hst]; rfl))) ?_
        intro nx W1 hs hc hst hm hw hget1 hoth1 htr1 hacc1
        step_w_all
        rw [← tickWord_two, hoth1 _ k21] at hst
        refine cpsW_sstore hs hc hst hm hw
          (fun h => hP hpeq hi _ h (Or.inr (by unfold SStoreKey; rw [hst]; rfl))) ?_
        intro nx W2 hs hc hst hm hw hget2 hoth2 htr2 hacc2
        have hWK : WorldKeeps ctx.recipient
            [tickWord f10 (wordOfInt tn) 1, tickWord f10 (wordOfInt tn) 2] W W2 :=
          ⟨htr2.trans htr1, fun a' ha => (hacc2 a' ha).trans (hacc1 a' ha), fun key hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
            unfold sget; rw [hoth2 _ hk.2, hoth1 _ hk.1]⟩
        step_w_all
        rw [hoth2 _ k02, hoth1 _ k01] at hst
        try norm_stack hst
        apply cpsW_branch hs hc hst hm hw
        · intro nx hw0 _ _ _ _ _
          exact absurd hw0 (by rw [hz8]; decide)
        · intro nx _ hs hc hst hm hw
          try dsimp only [t_4e88_c104] at hs
          step_w_all
          apply cpsW_jump hs hc hst hm hw
          intro nx g hg hs hc hst hm hw
          rw [show cert.prog[105]? = some t_4e72_c105 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          step_w_all
          rd
          try norm_stack hst
          refine cpsW_call2 c161_rule trivial nw_ok rfl hs hc hst hm hw ?_
          intro nx r hr hs hc hst hm hw
          try dsimp only [t_4e7d_c105] at hs
          step_w_all
          try simp only [scratch0, scratch32, hA.a11_64, hA.a9_32, hM.tn] at hm
          have hM1 := ((hM.write_scratch L0 (i := 0) (by omega)
            (U256.signextend (Bytes.toU256 [2]) (U256.signextend (Bytes.toU256 [2]) mv.tn))).write_scratch
            L0 (i := 32) (by omega) (f10 + Bytes.toU256 [4])).write_liq L0 (r.and mask128W)
          apply cpsW_jump hs hc hst hm hw
          intro nx g hg hs hc hst hm hw
          rw [show cert.prog[101]? = some t_4dc0_c101 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          refine seg101 hs hc hst hm hw L0 hM1 htn htn1 htn2 hzf
            fun nx M' T' hs hc hst hm hw hM' hT' => ?_
          -- the `Blanc/CL` side
          have hTR := hS.ticks tn htn24a htn24b (hInT hpeq hi)
          have hnetB := toInt_sar128_bounds (sget W ctx.recipient (tickSlot f10 (wordOfInt tn)))
          have hnet : ((sget W ctx.recipient (tickSlot f10 (wordOfInt tn))).arithmeticShiftRight
              (Bytes.toU256 [128]).toNat).toInt = (base.ticks tn).liquidityNet := by
            rw [← tickWord_zero]; exact hTR.net
          unfold sget at hnet hnetB
          have e1 : mv.liq.toNat % 2 ^ 128 = base.liquidity := by
            rw [hliq, Nat.mod_eq_of_lt hliqLt]
          have e2 : ((U256.signextend (Bytes.toU256 [15]) (Bytes.toU256 [] -
              ((Jaune.State.get W.state ctx.recipient).storage.get
                (tickSlot f10 (wordOfInt tn))).arithmeticShiftRight
                (Bytes.toU256 [128]).toNat)).toInt).bmod (2 ^ 128) =
              wrapI 128 (-(base.ticks tn).liquidityNet) := by
            rw [toInt_sx15, Int.bmod_bmod, U256.toInt_sub, toInt_zero, hnet, Int.zero_sub,
              bmod_eq_self (k := 256) (by decide) (by rw [← hnet]; norm_num only at hnetB ⊢; omega)
                (by rw [← hnet]; norm_num only at hnetB ⊢; omega), wrapI_eq_bmod (by decide)]
          rw [toNat_mask128_and, Nat.mod_mod, e1, e2] at hr
          have hr' := hr
          obtain ⟨hrv, hrlt⟩ := LiquidityMath.addDelta_eq hr'
          let info := base.ticks tn
          let info' : TickInfo := { info with
            feeGrowthOutside0 := crossOutside base.feeGrowth info.feeGrowthOutside0,
            feeGrowthOutside1 := crossOutside v.feeGrowthGlobal1 info.feeGrowthOutside1 }
          refine k nx M' W2
            { base with liquidity := r.toNat,
                        ticks := fun t => if t = tn then info' else base.ticks t,
                        tick := wrapI 24 (tn - 1) }
            T' (r.and mask128W) hs hc hst hm hw ?_ hM' (by rw [hT', hz']; rfl)
            (by rw [toNat_and_mask128, Nat.mod_eq_of_lt hrlt]) hrlt ?_ ⟨hWK, fun hnc => absurd ⟨hpeq, hi⟩ hnc⟩
          · unfold stepTail
            rw [if_pos hpeq, hi, hz']
            simp only [↓reduceIte]
            rw [hr']
            rfl
          · refine StorageRelOn.cross hS hX ?_ ?_ rfl rfl ?_
            · show ((Jaune.State.get W2.state ctx.recipient).storage.get _).toNat = _
              rw [hoth2 _ k21.symm, hget1, toNat_sub_eq_subW, hfg]
              exact congrArg (subW base.feeGrowth) hTR.out0
            · show ((Jaune.State.get W2.state ctx.recipient).storage.get _).toNat = _
              rw [hget2, toNat_sub_eq_subW]
              have := hS.fg1
              unfold sget at this
              rw [this]
              exact congrArg (subW v.feeGrowthGlobal1) hTR.out1
            · intro key h1 h2
              show (Jaune.State.get W2.state ctx.recipient).storage.get key =
                (Jaune.State.get W.state ctx.recipient).storage.get key
              rw [hoth2 _ h2, hoth1 _ h1]
      · intro nx hnz8 hs hc hst hm hw
        have hz' : zf = false := by
          cases h : zf
          · rfl
          · exact absurd (hzf.mpr h) hnz8
        try dsimp only [t_4e96_c100] at hs
        step_w_all
        try rd
        apply cpsW_jump hs hc hst hm hw
        intro nx g hg hs hc hst hm hw
        rw [show cert.prog[104]? = some t_4e3d_c104 from rfl] at hg
        obtain ⟨rfl⟩ := Option.some.inj hg
        step_w_all
        try rd
        try norm_stack hst
        have htn24a : -2 ^ 23 ≤ tn := by omega
        have htn24b : tn < 2 ^ 23 := by omega
        rw [keccak_two, tickSlot_eq htn htn24a htn24b, ← tickWord_one] at hst
        have hX := hAp.cross (hInT hpeq hi) htn24a htn24b
        have k21 : tickWord f10 (wordOfInt tn) 2 ≠ tickWord f10 (wordOfInt tn) 1 :=
          tickWord_ne (by decide)
        have k01 : tickSlot f10 (wordOfInt tn) ≠ tickWord f10 (wordOfInt tn) 1 := by
          rw [← tickWord_zero]; exact tickWord_ne (by decide)
        have k02 : tickSlot f10 (wordOfInt tn) ≠ tickWord f10 (wordOfInt tn) 2 := by
          rw [← tickWord_zero]; exact tickWord_ne (by decide)
        refine cpsW_sstore hs hc hst hm hw
          (fun h => hP hpeq hi _ h (Or.inl (by unfold SStoreKey; rw [hst]; rfl))) ?_
        intro nx W1 hs hc hst hm hw hget1 hoth1 htr1 hacc1
        step_w_all
        rw [← tickWord_two, hoth1 _ k21] at hst
        refine cpsW_sstore hs hc hst hm hw
          (fun h => hP hpeq hi _ h (Or.inr (by unfold SStoreKey; rw [hst]; rfl))) ?_
        intro nx W2 hs hc hst hm hw hget2 hoth2 htr2 hacc2
        have hWK : WorldKeeps ctx.recipient
            [tickWord f10 (wordOfInt tn) 1, tickWord f10 (wordOfInt tn) 2] W W2 :=
          ⟨htr2.trans htr1, fun a' ha => (hacc2 a' ha).trans (hacc1 a' ha), fun key hk => by
            simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk
            unfold sget; rw [hoth2 _ hk.2, hoth1 _ hk.1]⟩
        step_w_all
        rw [hoth2 _ k02, hoth1 _ k01] at hst
        try norm_stack hst
        apply cpsW_branch hs hc hst hm hw
        · intro nx _ hs hc hst hm hw
          try dsimp only [t_4e72_c105] at hs
          step_w_all
          rd
          try norm_stack hst
          refine cpsW_call2 c161_rule trivial nw_ok rfl hs hc hst hm hw ?_
          intro nx r hr hs hc hst hm hw
          try dsimp only [t_4e7d_c105] at hs
          step_w_all
          try simp only [scratch0, scratch32, hA.a11_64, hA.a9_32, hM.tn] at hm
          have hM1 := ((hM.write_scratch L0 (i := 0) (by omega)
            (U256.signextend (Bytes.toU256 [2]) (U256.signextend (Bytes.toU256 [2]) mv.tn))).write_scratch
            L0 (i := 32) (by omega) (f10 + Bytes.toU256 [4])).write_liq L0 (r.and mask128W)
          apply cpsW_jump hs hc hst hm hw
          intro nx g hg hs hc hst hm hw
          rw [show cert.prog[101]? = some t_4dc0_c101 from rfl] at hg
          obtain ⟨rfl⟩ := Option.some.inj hg
          refine seg101 hs hc hst hm hw L0 hM1 htn htn1 htn2 hzf
            fun nx M' T' hs hc hst hm hw hM' hT' => ?_
          -- the `Blanc/CL` side
          have hTR := hS.ticks tn htn24a htn24b (hInT hpeq hi)
          have hnetB := toInt_sar128_bounds (sget W ctx.recipient (tickSlot f10 (wordOfInt tn)))
          have hnet : ((sget W ctx.recipient (tickSlot f10 (wordOfInt tn))).arithmeticShiftRight
              (Bytes.toU256 [128]).toNat).toInt = (base.ticks tn).liquidityNet := by
            rw [← tickWord_zero]; exact hTR.net
          unfold sget at hnet hnetB
          have e1 : mv.liq.toNat % 2 ^ 128 = base.liquidity := by
            rw [hliq, Nat.mod_eq_of_lt hliqLt]
          have e2 : (((Jaune.State.get W.state ctx.recipient).storage.get
                (tickSlot f10 (wordOfInt tn))).arithmeticShiftRight
                (Bytes.toU256 [128]).toNat).toInt.bmod (2 ^ 128) =
              (base.ticks tn).liquidityNet := by
            rw [hnet, bmod_eq_self (k := 128) (by decide) (by rw [← hnet]; norm_num only at hnetB ⊢; omega)
                (by rw [← hnet]; norm_num only at hnetB ⊢; omega)]
          rw [toNat_mask128_and, Nat.mod_mod, e1, e2] at hr
          have hr' : LiquidityMath.addDelta base.liquidity (base.ticks tn).liquidityNet = some r.toNat := hr
          obtain ⟨hrv, hrlt⟩ := LiquidityMath.addDelta_eq hr'
          let info := base.ticks tn
          let info' : TickInfo := { info with
            feeGrowthOutside0 := crossOutside v.feeGrowthGlobal0 info.feeGrowthOutside0,
            feeGrowthOutside1 := crossOutside base.feeGrowth info.feeGrowthOutside1 }
          refine k nx M' W2
            { base with liquidity := r.toNat,
                        ticks := fun t => if t = tn then info' else base.ticks t,
                        tick := tn }
            T' (r.and mask128W) hs hc hst hm hw ?_ hM' (by rw [hT', hz']; rfl)
            (by rw [toNat_and_mask128, Nat.mod_eq_of_lt hrlt]) hrlt ?_ ⟨hWK, fun hnc => absurd ⟨hpeq, hi⟩ hnc⟩
          · unfold stepTail
            rw [if_pos hpeq, hi, hz']
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hr']
            rfl
          · refine StorageRelOn.cross hS hX ?_ ?_ rfl rfl ?_
            · show ((Jaune.State.get W2.state ctx.recipient).storage.get _).toNat = _
              rw [hoth2 _ k21.symm, hget1, toNat_sub_eq_subW]
              have := hS.fg0
              unfold sget at this
              rw [this]
              exact congrArg (subW v.feeGrowthGlobal0) hTR.out0
            · show ((Jaune.State.get W2.state ctx.recipient).storage.get _).toNat = _
              rw [hget2, toNat_sub_eq_subW, hfg]
              exact congrArg (subW base.feeGrowth) hTR.out1
            · intro key h1 h2
              show (Jaune.State.get W2.state ctx.recipient).storage.get key =
                (Jaune.State.get W.state ctx.recipient).storage.get key
              rw [hoth2 _ h2, hoth1 _ h1]
        · intro nx hw0 _ _ _ _ _
          exact absurd (U256.eqCheck_ne_zero_iff.mp hw0) hnz8

  · intro nx hnz hs hc hst hm hw
    have hpe : mv.price ≠ mv.pNext := fun h => hnz (eqCheck_zero_eqCheck.mpr h)
    try dsimp only [t_4ec2_c100] at hs
    step_w_all
    rd
    have es : mv.start.and mask160W = mv.start := and_mask160_of_lt (by omega)
    rw [es] at hst
    have hpne : base.sqrtPrice ≠ pNext := by
      intro h; apply hpe; apply U256.toNat_inj; omega
    apply cpsW_branch hs hc hst hm hw
    · intro nx hz hs hc hst hm hw
      have hps : mv.price = mv.start := U256.sub_eq_zero_iff'.mp hz
      try dsimp only [t_4ee1_c106] at hs
      step_w_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[103]? = some t_4dfc_c103 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      try dsimp only [t_4dfc_c103] at hs
      step_w_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[190]? = some t_4ad3_c190 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      norm_stack hst
      refine k nx M W base mv.tick mv.liq hs hc hst hm hw ?_ hM htick hliq hliqLt hS
        ⟨WorldKeeps.refl _ _ _, fun _ => rfl⟩
      unfold stepTail
      rw [if_neg hpne, if_neg (by rw [← hprice, ← hstart, hps]; exact not_not.mpr rfl)]
      rfl
    · intro nx hnz hs hc hst hm hw
      have hpst : mv.price ≠ mv.start := fun h => hnz (U256.sub_eq_zero_iff'.mpr h)
      try dsimp only [t_4ee7_c100] at hs
      step_w_all
      refine cpsW_call1 h158 (by omega) nw_ok rfl hs hc hst hm hw ?_
      intro nx r hr hs hc hst hm hw
      try dsimp only [t_4ef0_c100] at hs
      step_w_all
      try simp only [hA.a11_32] at hm
      have hM' := hM.write_tick L0 (U256.signextend (Bytes.toU256 [2]) r)
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[106]? = some t_4ee1_c106 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      try dsimp only [t_4ee1_c106] at hs
      step_w_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[103]? = some t_4dfc_c103 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      try dsimp only [t_4dfc_c103] at hs
      step_w_all
      apply cpsW_jump hs hc hst hm hw
      intro nx g hg hs hc hst hm hw
      rw [show cert.prog[190]? = some t_4ad3_c190 from rfl] at hg
      obtain ⟨rfl⟩ := Option.some.inj hg
      norm_stack hst
      refine k nx _ W { base with tick := (r.toInt).bmod (2 ^ 24) } _ mv.liq hs hc hst hm hw ?_ hM'
        (wrapI24_sx2 r) hliq hliqLt hS ⟨WorldKeeps.refl _ _ _, fun _ => rfl⟩
      unfold stepTail
      have hps : base.sqrtPrice ≠ start := by
        intro h; apply hpst; apply U256.toNat_inj; omega
      rw [if_neg hpne, if_pos hps, ← hprice, hr]
      rfl

end Blanc.Lift.UniswapV4.PoolManager
