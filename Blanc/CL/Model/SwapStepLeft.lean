import Blanc.CL.Model.SwapRun

/-!
# One leftward swap iteration keeps the run's invariant and law

`step_left`: for a swap with the price falling (`zeroForOne`), one returning iteration of the
loop from a run that keeps `RunInv` keeps it, and, when the swap's total input stays within
`2^127` (which a returning swap's final `toInt128` gives), keeps `RunLaw`.

The iteration is a stretch (`stretch_left`, from the bitmap search: no initialised tick in
`(tickNext, tick]`), then, when it reaches an initialised next tick, a crossing. Three cases:
it crosses an initialised tick (stretch to `tickNext`, cross to `tickNext − 1`); it reaches an
uninitialised one (a stretch to `tickNext − 1`); it stops short (a stretch to the tick of the
price reached). The step law is `step_law_left`; the crossing keeps the potential.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath SwapMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

theorem target_left (x l : Nat) : getSqrtPriceTarget true x l = if x < l then l else x := by
  unfold getSqrtPriceTarget
  by_cases hc : x < l
  · rw [if_pos hc, if_neg]
    simp only [decide_eq_true hc, bne_self_eq_false, Bool.false_eq_true, not_false_eq_true]
  · rw [if_neg hc, if_pos]
    simp only [decide_eq_false hc, Bool.bne_true, Bool.not_false]

theorem step_left {s : Pool K} {q : SwapParams} {pf sf : Nat} {r r' : SwapRun}
    (C : SwapCtx q pf sf) (hz : q.zeroForOne = true) (I : RunInv s q r)
    (hne : ¬(r.remaining = 0 ∨ r.sqrtPrice = q.sqrtPriceLimit))
    (h : swapStep s q pf sf r = some r') :
    RunInv s q r' ∧ (RunLaw s q r → paidSum r'.steps ≤ 2 ^ 127 → RunLaw s q r') := by
  obtain ⟨tn, init, pNext, st, hN, hp, hst, hpr, hfg, hatp, ⟨cr, hsteps⟩, hamt, htick⟩ :=
    swapStep_spec h
  have hrem0 : r.remaining ≠ 0 := fun e => hne (Or.inl e)
  obtain ⟨am1, am2, am3⟩ := amounts_step C I hrem0 hst hamt hsteps rfl rfl rfl rfl hatp
  have wf : WellFormed (r.pool s true) := by have := I.wf; rw [hz] at this; exact this
  have hlim0 : q.sqrtPriceLimit ≤ r.sqrtPrice := by
    have := I.lim; rw [hz, if_pos rfl] at this; exact this
  have hlimC : minSqrtPrice < q.sqrtPriceLimit := by
    have := C.lim; rw [hz, if_pos rfl] at this; exact this
  rw [hz] at hN hst htick
  unfold TickStep at htick
  rw [← run_bitmap (zf := true) I.gross] at hN
  have hsp : 1 ≤ s.tickSpacing ∧ s.tickSpacing ≤ 32767 := wf.spacing
  have hτ : -887272 ≤ r.tick ∧ r.tick < 887272 := wf.tickRange
  have htp : sqrtPriceAtTick r.tick ≤ r.sqrtPrice ∧ r.sqrtPrice ≤ sqrtPriceAtTick (r.tick + 1) :=
    wf.tickPrice
  have hpr0 : minSqrtPrice ≤ r.sqrtPrice ∧ r.sqrtPrice < maxSqrtPrice := wf.price
  have hmin := sqrtPriceAtTick_minTick
  obtain ⟨b1, b2, b3⟩ := nextInit_lte_spec (sp := s.tickSpacing) (τ := r.tick)
    (r.pool s true).bitmapWord (fun t => ((r.pool s true).ticks t).gross) hsp.1 hsp.2
    (by omega) (by omega) (fun w j hj => (bitmapWord_spec _ w).2 j hj) wf.aligned
  rw [hN] at b1 b2 b3
  dsimp only at b1 b2 b3
  have hT : clampTick tn = if tn ≤ -887272 then -887272 else tn := by
    unfold clampTick; split_ifs <;> omega
  have hT1 : -887272 ≤ clampTick tn := by rw [hT]; split_ifs <;> omega
  have hT2 : clampTick tn ≤ r.tick := by rw [hT]; split_ifs <;> omega
  have hT3 : tn ≤ clampTick tn := by rw [hT]; split_ifs <;> omega
  have hT4 : -887272 < clampTick tn → clampTick tn = tn := by rw [hT]; split_ifs <;> omega
  clear hT
  generalize clampTick tn = T at *
  rw [getSqrtPriceAtTick_some hT1 (by omega), Option.some.injEq] at hp
  subst hp
  generalize htgd : getSqrtPriceTarget true (sqrtPriceAtTick T) q.sqrtPriceLimit = tg at hst
  rw [target_left] at htgd
  have hPT : sqrtPriceAtTick T ≤ r.sqrtPrice :=
    le_trans (sqrtPriceAtTick_le hT1 hT2 (by omega)) htp.1
  have htg1 : q.sqrtPriceLimit ≤ tg ∧ sqrtPriceAtTick T ≤ tg ∧ tg ≤ r.sqrtPrice := by
    rw [← htgd]; split_ifs <;> omega
  have htg0 : 0 < tg := by unfold minSqrtPrice at hlimC; omega
  have hp160 : r.sqrtPrice < 2 ^ 160 := by have := hpr0.2; unfold maxSqrtPrice at this; omega
  obtain ⟨l1, l2, -, -⟩ := computeSwapStep_laws_left hp160 htg0 htg1.2.2 wf.activeLt hst
  have hprice : minSqrtPrice ≤ st.sqrtPriceNext ∧ st.sqrtPriceNext < maxSqrtPrice :=
    ⟨by omega, by omega⟩
  have hg0 : (0 : Int) ≤ ((stepGrowth (subW st.feeAmount (protocolPart pf sf st.amountIn
      st.feeAmount)) r.liquidity : Nat) : Int) := Int.natCast_nonneg _
  -- the three cases
  have key : WellFormed (r'.pool s true) ∧ (st.amountIn + st.feeAmount ≤ 2 ^ 127 →
      (r'.pool s true).potential 0 + protocolPart pf sf st.amountIn st.feeAmount
        ≤ (r.pool s true).potential 0 + (st.amountIn + st.feeAmount) ∧
      (r'.pool s true).potential 1 ≤ (r.pool s true).potential 1 - st.amountOut) ∧
      ∀ t, (r'.ticks t).gross = (r.ticks t).gross := by
    rcases htick with ⟨hc, hi, htk, hliq, htks⟩ | ⟨hc, hi, htk, hliq, htks⟩ |
      ⟨hc, hliq, htks, hmv1, hmv2⟩
    · -- crossing an initialised tick
      have hTm : -887272 < T := by
        by_contra hcon
        have : T = -887272 := by omega
        subst this; omega
      have hTt := hT4 hTm
      rw [if_pos rfl, wrapI24_of_bounds (by omega) (by omega)] at htk
      rw [if_pos rfl] at hliq
      have hgr : 0 < (r.ticks T).gross := by rw [hTt]; exact b3.mp hi
      have hnet : -((r.ticks T).gross : Int) ≤ (r.ticks T).net ∧ (r.ticks T).net ≤ (r.ticks T).gross :=
        net_abs_le wf T
      have hgl : (r.ticks T).gross < 2 ^ 127 := wf.grossLt T
      rw [wrapI_of_inI (by norm_num only) (by unfold InI; norm_num only; omega)] at hliq
      obtain ⟨hL1, hL2⟩ := LiquidityMath.addDelta_eq hliq
      have hS := stretch_left wf (B := T) (t' := T) (p' := st.sqrtPriceNext) hT1 (le_refl _) hT2
        (fun t h1 h2 => b2 t (by omega) h2) (by omega) l2
      have hTP : sqrtPriceAtTick T ≤ sqrtPriceAtTick (T + 1) := sqrtPriceAtTick_le hT1 (by omega) (by omega)
      have wf1 := afterStretch_wellFormed wf hS hprice ⟨hT1, by omega⟩ ⟨by omega, by omega⟩ hg0
        (le_refl 0)
      have hTP' : sqrtPriceAtTick (T - 1) ≤ sqrtPriceAtTick T :=
        sqrtPriceAtTick_le (by omega) (by omega) (by omega)
      have wf2 := cross_wellFormed wf1 (t := T) (t' := T - 1) (L' := r'.liquidity)
        (Or.inl ⟨rfl, rfl⟩) hgr ⟨by omega, by omega⟩
        ⟨by show sqrtPriceAtTick (T - 1) ≤ st.sqrtPriceNext; omega,
          by show st.sqrtPriceNext ≤ sqrtPriceAtTick (T - 1 + 1); rw [sub_add_cancel]; omega⟩
        (by rw [if_pos rfl]; exact hL1) hL2
      have e := pool_cross_left (t1 := T) hfg htks
      rw [hpr, htk] at e
      refine ⟨by rw [e]; exact wf2, fun hig => ?_, fun t => ?_⟩
      · rw [e, cross_potential (t := T) (t' := T - 1) wf1 (Or.inl ⟨rfl, rfl⟩),
          cross_potential (t := T) (t' := T - 1) wf1 (Or.inl ⟨rfl, rfl⟩)]
        exact step_law_left wf htg0 htg1.2.2 hst C.hpf C.hpf1 C.hsf hig hS
      · rw [htks]
        by_cases ht : t = T
        · subst ht; rw [Function.update_self]; rfl
        · rw [Function.update_of_ne ht]
    · -- reaching an uninitialised tick
      have hTm : -887272 < T := by
        by_contra hcon
        have : T = -887272 := by omega
        subst this; omega
      have hTt := hT4 hTm
      rw [if_pos rfl, wrapI24_of_bounds (by omega) (by omega)] at htk
      have hg0T : (r.ticks T).gross = 0 := by
        rw [hi] at b3
        by_contra hcon
        exact absurd (b3.mpr (by rw [← hTt]; exact Nat.pos_of_ne_zero hcon)) Bool.false_ne_true
      have hS := stretch_left wf (B := T - 1) (t' := T - 1) (p' := st.sqrtPriceNext) (by omega)
        (le_refl _) (by show T - 1 ≤ r.tick; omega)
        (fun t h1 h2 => by
          rcases Int.lt_or_eq_of_le (show T ≤ t by omega) with hlt | heq
          · exact b2 t (by omega) h2
          · rw [← heq]; exact hg0T)
        (by rw [hc]; exact sqrtPriceAtTick_le (by omega) (by omega) (by omega)) l2
      have e := pool_stretch_left (s := s) hfg hliq htks
      rw [hpr, htk] at e
      refine ⟨by
        rw [e]
        exact afterStretch_wellFormed wf hS hprice ⟨by omega, by omega⟩
          ⟨by rw [hc]; exact sqrtPriceAtTick_le (by omega) (by omega) (by omega),
            by rw [sub_add_cancel]; omega⟩ hg0 (le_refl 0), fun hig => ?_, fun t => by rw [htks]⟩
      rw [e]
      exact step_law_left wf htg0 htg1.2.2 hst C.hpf C.hpf1 C.hsf hig hS
    · -- stopping short of the next tick
      have ht' : -887272 ≤ r'.tick ∧ r'.tick < 887272 ∧ T ≤ r'.tick ∧ r'.tick ≤ r.tick ∧
          sqrtPriceAtTick r'.tick ≤ st.sqrtPriceNext ∧
          st.sqrtPriceNext ≤ sqrtPriceAtTick (r'.tick + 1) := by
        by_cases hm : st.sqrtPriceNext = r.sqrtPrice
        · rw [hmv2 hm, hm]
          exact ⟨hτ.1, hτ.2, hT2, le_refl _, htp.1, htp.2⟩
        · obtain ⟨g1, g2, g3, g4⟩ := getTickAtSqrtPrice_spec (hmv1 hm)
          have a1 : T < r'.tick + 1 := lt_of_sqrtPriceAtTick_lt (by omega) (by omega) (by omega)
          have a2 : r'.tick < r.tick + 1 :=
            lt_of_sqrtPriceAtTick_lt (by omega) (by omega) (by omega)
          exact ⟨g1, g2, by omega, by omega, g3, by omega⟩
      have hS := stretch_left wf (B := T) (t' := r'.tick) (p' := st.sqrtPriceNext) hT1 ht'.2.2.1
        ht'.2.2.2.1 (fun t h1 h2 => b2 t (by omega) h2) (by omega) l2
      have e := pool_stretch_left (s := s) hfg hliq htks
      rw [hpr] at e
      refine ⟨by
        rw [e]
        exact afterStretch_wellFormed wf hS hprice ⟨ht'.1, ht'.2.1⟩ ht'.2.2.2.2 hg0 (le_refl 0),
        fun hig => ?_, fun t => by rw [htks]⟩
      rw [e]
      exact step_law_left wf htg0 htg1.2.2 hst C.hpf C.hpf1 C.hsf hig hS
  obtain ⟨wf', hlaw, hgr'⟩ := key
  refine ⟨⟨by rw [hz]; exact wf', fun t => (hgr' t).trans (I.gross t),
    by rw [hz, if_pos rfl, hpr]; omega, am1, am2, am3⟩, fun L hb => ?_⟩
  have hig : st.amountIn + st.feeAmount ≤ 2 ^ 127 := by
    rw [hsteps, paidSum_cons] at hb; dsimp only at hb; omega
  obtain ⟨i1, i2⟩ := hlaw hig
  have lIn := L.lawIn
  have lOut := L.lawOut
  have e1 : inSide true = 0 := rfl
  have e2 : outSide true = 1 := rfl
  rw [hz, e1] at lIn
  rw [hz, e2] at lOut
  constructor
  · rw [hz, e1, hsteps, protSum_cons, paidSum_cons]
    push_cast at i1 ⊢
    linarith
  · rw [hz, e2, hsteps, outSum_cons]
    push_cast at i2 ⊢
    linarith

end Blanc.CL.Model
