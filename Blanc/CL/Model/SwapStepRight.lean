import Blanc.CL.Model.SwapRun

/-!
# One rightward swap iteration keeps the run's invariant and law

`step_right`: the mirror of `step_left` for a swap with the price rising. The bitmap search
finds no initialised tick in `(tick, tickNext)`; a step that crosses an initialised next tick
is a stretch to `tickNext − 1` then a crossing to `tickNext`; one that reaches an uninitialised
next tick is a stretch to `tickNext`; one that stops short is a stretch to the tick of the price
reached. The target may equal the price (the price sits on the next tick's price after a
leftward crossing ended there): `step_law_right_le`.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath SwapMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

theorem target_right (x l : Nat) : getSqrtPriceTarget false x l = if x < l then x else l := by
  unfold getSqrtPriceTarget
  by_cases hc : x < l
  · rw [if_pos hc, if_pos]
    simp only [decide_eq_true hc, Bool.bne_false]
  · rw [if_neg hc, if_neg]
    simp only [decide_eq_false hc, Bool.bne_false, Bool.false_eq_true, not_false_eq_true]

theorem step_right {s : Pool K} {q : SwapParams} {pf sf : Nat} {r r' : SwapRun}
    (C : SwapCtx q pf sf) (hz : q.zeroForOne = false) (I : RunInv s q r)
    (hne : ¬(r.remaining = 0 ∨ r.sqrtPrice = q.sqrtPriceLimit))
    (h : swapStep s q pf sf r = some r') :
    RunInv s q r' ∧ (RunLaw s q r → paidSum r'.steps ≤ 2 ^ 127 → RunLaw s q r') := by
  obtain ⟨tn, init, pNext, st, hN, hp, hst, hpr, hfg, hatp, ⟨cr, hsteps⟩, hamt, htick⟩ :=
    swapStep_spec h
  have hrem0 : r.remaining ≠ 0 := fun e => hne (Or.inl e)
  have hlne : r.sqrtPrice ≠ q.sqrtPriceLimit := fun e => hne (Or.inr e)
  obtain ⟨am1, am2, am3⟩ := amounts_step C I hrem0 hst hamt hsteps rfl rfl rfl rfl hatp
  have wf : WellFormed (r.pool s false) := by have := I.wf; rw [hz] at this; exact this
  have hlim0 : r.sqrtPrice ≤ q.sqrtPriceLimit := by
    have := I.lim; rw [hz, if_neg Bool.false_ne_true] at this; exact this
  have hlimC : q.sqrtPriceLimit < maxSqrtPrice := by
    have := C.lim; rw [hz, if_neg Bool.false_ne_true] at this; exact this
  rw [hz] at hN hst htick
  unfold TickStep at htick
  rw [← run_bitmap (zf := false) I.gross] at hN
  have hsp : 1 ≤ s.tickSpacing ∧ s.tickSpacing ≤ 32767 := wf.spacing
  have hτ : -887272 ≤ r.tick ∧ r.tick < 887272 := wf.tickRange
  have htp : sqrtPriceAtTick r.tick ≤ r.sqrtPrice ∧ r.sqrtPrice ≤ sqrtPriceAtTick (r.tick + 1) :=
    wf.tickPrice
  have hpr0 : minSqrtPrice ≤ r.sqrtPrice ∧ r.sqrtPrice < maxSqrtPrice := wf.price
  have hmax := sqrtPriceAtTick_maxTick
  obtain ⟨b1, b2, b3⟩ := nextInit_gt_spec (sp := s.tickSpacing) (τ := r.tick)
    (r.pool s false).bitmapWord (fun t => ((r.pool s false).ticks t).gross) hsp.1 hsp.2
    (by omega) (by omega) (fun w => (bitmapWord_spec _ w).1)
    (fun w j hj => (bitmapWord_spec _ w).2 j hj) wf.aligned
  rw [hN] at b1 b2 b3
  dsimp only at b1 b2 b3
  have hT : clampTick tn = if 887272 ≤ tn then 887272 else tn := by
    unfold clampTick; split_ifs <;> omega
  have hT1 : r.tick < clampTick tn := by rw [hT]; split_ifs <;> omega
  have hT2 : clampTick tn ≤ 887272 := by rw [hT]; split_ifs <;> omega
  have hT3 : clampTick tn ≤ tn := by rw [hT]; split_ifs <;> omega
  have hT4 : clampTick tn < 887272 → clampTick tn = tn := by rw [hT]; split_ifs <;> omega
  clear hT
  generalize clampTick tn = T at *
  rw [getSqrtPriceAtTick_some (by omega) hT2, Option.some.injEq] at hp
  subst hp
  generalize htgd : getSqrtPriceTarget false (sqrtPriceAtTick T) q.sqrtPriceLimit = tg at hst
  rw [target_right] at htgd
  have hPT : r.sqrtPrice ≤ sqrtPriceAtTick T :=
    le_trans htp.2 (sqrtPriceAtTick_le (by omega) (by omega) hT2)
  have htg1 : tg ≤ q.sqrtPriceLimit ∧ tg ≤ sqrtPriceAtTick T ∧ r.sqrtPrice ≤ tg := by
    rw [← htgd]; split_ifs <;> omega
  have hp0 : 0 < r.sqrtPrice := by have := hpr0.1; unfold minSqrtPrice at this; omega
  have htg160 : tg < 2 ^ 160 := by unfold maxSqrtPrice at hlimC; omega
  have hp160 : r.sqrtPrice < 2 ^ 160 := by omega
  have hpb : r.sqrtPrice ≤ st.sqrtPriceNext ∧ st.sqrtPriceNext ≤ tg := by
    rcases Nat.lt_or_eq_of_le htg1.2.2 with hlt | heq
    · obtain ⟨l1, l2, -, -⟩ := computeSwapStep_laws_right hp0 hlt htg160 wf.activeLt hst
      exact ⟨l1, l2⟩
    · rw [← heq] at hst
      obtain ⟨l1, l2, -, -⟩ := computeSwapStep_laws_left hp160 hp0 (le_refl _) wf.activeLt hst
      omega
  have hprice : minSqrtPrice ≤ st.sqrtPriceNext ∧ st.sqrtPriceNext < maxSqrtPrice :=
    ⟨by omega, by omega⟩
  have hg0 : (0 : Int) ≤ ((stepGrowth (subW st.feeAmount (protocolPart pf sf st.amountIn
      st.feeAmount)) r.liquidity : Nat) : Int) := Int.natCast_nonneg _
  have key : WellFormed (r'.pool s false) ∧ (st.amountIn + st.feeAmount ≤ 2 ^ 127 →
      (r'.pool s false).potential 1 + protocolPart pf sf st.amountIn st.feeAmount
        ≤ (r.pool s false).potential 1 + (st.amountIn + st.feeAmount) ∧
      (r'.pool s false).potential 0 ≤ (r.pool s false).potential 0 - st.amountOut) ∧
      ∀ t, (r'.ticks t).gross = (r.ticks t).gross := by
    rcases htick with ⟨hc, hi, htk, hliq, htks⟩ | ⟨hc, hi, htk, hliq, htks⟩ |
      ⟨hc, hliq, htks, hmv1, hmv2⟩
    · -- crossing an initialised tick
      have hTm : T < 887272 := by
        by_contra hcon
        have : T = 887272 := by omega
        subst this; omega
      have hTt := hT4 hTm
      rw [if_neg Bool.false_ne_true] at htk hliq
      have hgr : 0 < (r.ticks T).gross := by rw [hTt]; exact b3.mp hi
      obtain ⟨hL1, hL2⟩ := LiquidityMath.addDelta_eq hliq
      have hS := stretch_right wf (C := T - 1) (t' := T - 1) (p' := st.sqrtPriceNext) (by omega)
        (by show r.tick ≤ T - 1; omega) (le_refl _)
        (fun t h1 h2 => b2 t h1 (by omega)) hpb.1 (by rw [sub_add_cancel]; omega)
      have hTP : sqrtPriceAtTick T ≤ sqrtPriceAtTick (T + 1) :=
        sqrtPriceAtTick_le (by omega) (by omega) (by omega)
      have hTP' : sqrtPriceAtTick (T - 1) ≤ sqrtPriceAtTick T :=
        sqrtPriceAtTick_le (by omega) (by omega) (by omega)
      have wf1 := afterStretch_wellFormed wf hS hprice ⟨by omega, by omega⟩
        ⟨by omega, by rw [sub_add_cancel]; omega⟩ (le_refl 0) hg0
      have wf2 := cross_wellFormed wf1 (t := T) (t' := T) (L' := r'.liquidity)
        (Or.inr ⟨rfl, rfl⟩) hgr ⟨by omega, by omega⟩
        ⟨by show sqrtPriceAtTick T ≤ st.sqrtPriceNext; omega,
          by show st.sqrtPriceNext ≤ sqrtPriceAtTick (T + 1); omega⟩
        (by rw [if_neg (by omega)]; exact hL1) hL2
      have e := pool_cross_right (t1 := T - 1) hfg htks
      rw [hpr, htk] at e
      refine ⟨by rw [e]; exact wf2, fun hig => ?_, fun t => ?_⟩
      · rw [e, cross_potential (t := T) (t' := T) wf1 (Or.inr ⟨rfl, rfl⟩),
          cross_potential (t := T) (t' := T) wf1 (Or.inr ⟨rfl, rfl⟩)]
        exact step_law_right_le wf htg1.2.2 htg160 hst C.hpf C.hpf1 C.hsf hig hS
      · rw [htks]
        by_cases ht : t = T
        · subst ht; rw [Function.update_self]; rfl
        · rw [Function.update_of_ne ht]
    · -- reaching an uninitialised tick
      have hTm : T < 887272 := by
        by_contra hcon
        have : T = 887272 := by omega
        subst this; omega
      have hTt := hT4 hTm
      rw [if_neg Bool.false_ne_true] at htk
      have hg0T : (r.ticks T).gross = 0 := by
        rw [hi] at b3
        by_contra hcon
        exact absurd (b3.mpr (by rw [← hTt]; exact Nat.pos_of_ne_zero hcon)) Bool.false_ne_true
      have hTP : sqrtPriceAtTick T ≤ sqrtPriceAtTick (T + 1) :=
        sqrtPriceAtTick_le (by omega) (by omega) (by omega)
      have hS := stretch_right wf (C := T) (t' := T) (p' := st.sqrtPriceNext) hTm
        (by show r.tick ≤ T; omega) (le_refl _)
        (fun t h1 h2 => by
          rcases Int.lt_or_eq_of_le h2 with hlt | heq
          · exact b2 t h1 (by omega)
          · rw [heq]; exact hg0T)
        hpb.1 (by omega)
      have e := pool_stretch_right (s := s) hfg hliq htks
      rw [hpr, htk] at e
      refine ⟨by
        rw [e]
        exact afterStretch_wellFormed wf hS hprice ⟨by omega, hTm⟩ ⟨by omega, by omega⟩
          (le_refl 0) hg0, fun hig => ?_, fun t => by rw [htks]⟩
      rw [e]
      exact step_law_right_le wf htg1.2.2 htg160 hst C.hpf C.hpf1 C.hsf hig hS
    · -- stopping short of the next tick
      have ht' : -887272 ≤ r'.tick ∧ r'.tick < 887272 ∧ r.tick ≤ r'.tick ∧ r'.tick ≤ T - 1 ∧
          sqrtPriceAtTick r'.tick ≤ st.sqrtPriceNext ∧
          st.sqrtPriceNext ≤ sqrtPriceAtTick (r'.tick + 1) := by
        by_cases hm : st.sqrtPriceNext = r.sqrtPrice
        · rw [hmv2 hm, hm]
          exact ⟨hτ.1, hτ.2, le_refl _, by omega, htp.1, htp.2⟩
        · obtain ⟨g1, g2, g3, g4⟩ := getTickAtSqrtPrice_spec (hmv1 hm)
          have a1 : r'.tick < T := lt_of_sqrtPriceAtTick_lt (by omega) (by omega) (by omega)
          have a2 : r.tick < r'.tick + 1 :=
            lt_of_sqrtPriceAtTick_lt (by omega) (by omega) (by omega)
          exact ⟨g1, g2, by omega, by omega, g3, by omega⟩
      have hS := stretch_right wf (C := T - 1) (t' := r'.tick) (p' := st.sqrtPriceNext)
        (by omega) ht'.2.2.1 ht'.2.2.2.1 (fun t h1 h2 => b2 t h1 (by omega)) hpb.1
        (by rw [sub_add_cancel]; omega)
      have e := pool_stretch_right (s := s) hfg hliq htks
      rw [hpr] at e
      refine ⟨by
        rw [e]
        exact afterStretch_wellFormed wf hS hprice ⟨ht'.1, ht'.2.1⟩ ht'.2.2.2.2 (le_refl 0) hg0,
        fun hig => ?_, fun t => by rw [htks]⟩
      rw [e]
      exact step_law_right_le wf htg1.2.2 htg160 hst C.hpf C.hpf1 C.hsf hig hS
  obtain ⟨wf', hlaw, hgr'⟩ := key
  refine ⟨⟨by rw [hz]; exact wf', fun t => (hgr' t).trans (I.gross t),
    by rw [hz, if_neg Bool.false_ne_true, hpr]; omega, am1, am2, am3⟩, fun L hb => ?_⟩
  have hig : st.amountIn + st.feeAmount ≤ 2 ^ 127 := by
    rw [hsteps, paidSum_cons] at hb; dsimp only at hb; omega
  obtain ⟨i1, i2⟩ := hlaw hig
  have lIn := L.lawIn
  have lOut := L.lawOut
  have e1 : inSide false = 1 := rfl
  have e2 : outSide false = 0 := rfl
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
