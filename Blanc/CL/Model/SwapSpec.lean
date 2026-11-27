import Blanc.CL.Model.StepLaw

/-!
# One iteration of the model's swap loop, read off

`swapStep_spec`: what a returning `swapStep` is made of. The search's result `(tn, init)`, the
next tick (clamped), its price, the step's result `st`; the price, growth, protocol amount and
step record it leaves; the amounts (`AmountStep`, by kind); and the tick, liquidity and tick
records (`TickStep`): a crossing of an initialised next tick, a reach of an uninitialised one,
or a stop short of it.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath SwapMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-- The next tick clamped to the tick domain (`swapStep`'s `tickNext`). -/
def clampTick (t : Int) : Int := if t ≤ -887272 then -887272 else if 887272 ≤ t then 887272 else t

/-- The amounts of one step, by kind (exact output, exact input). -/
def AmountStep (q : SwapParams) (st : StepResult) (r r' : SwapRun) : Prop :=
  (0 < q.amountSpecified → ∃ o paid paid', toInt256 st.amountOut = some o ∧
      r'.remaining = wrapI 256 (r.remaining - o) ∧ checkedAddW st.amountIn st.feeAmount = some paid ∧
      toInt256 paid = some paid' ∧ checkedI 256 (r.calculated - paid') = some r'.calculated) ∧
  (¬ 0 < q.amountSpecified → ∃ paid o, toInt256 (addW st.amountIn st.feeAmount) = some paid ∧
      r'.remaining = wrapI 256 (r.remaining + paid) ∧ toInt256 st.amountOut = some o ∧
      checkedI 256 (r.calculated + o) = some r'.calculated)

/-- The tick record after crossing `t` in a run, with the input side's growth `fg`. -/
def crossedTick (s : Pool K) (zf : Bool) (fg : Int) (info : Tick) : Tick :=
  { info with out0 := (if zf then fg else s.global0) - info.out0,
              out1 := (if zf then s.global1 else fg) - info.out1 }

/-- The tick, liquidity and tick records one step leaves. -/
def TickStep (s : Pool K) (zf : Bool) (r r' : SwapRun) (tn : Int) (init : Bool) (pNext : Nat)
    (p' : Nat) : Prop :=
  (p' = pNext ∧ init = true ∧
    r'.tick = (if zf then wrapI 24 (clampTick tn - 1) else clampTick tn) ∧
    LiquidityMath.addDelta r.liquidity
      (if zf then wrapI 128 (-(r.ticks (clampTick tn)).net) else (r.ticks (clampTick tn)).net)
        = some r'.liquidity ∧
    r'.ticks = Function.update r.ticks (clampTick tn)
      (crossedTick s zf r'.feeGrowth (r.ticks (clampTick tn)))) ∨
  (p' = pNext ∧ init = false ∧
    r'.tick = (if zf then wrapI 24 (clampTick tn - 1) else clampTick tn) ∧
    r'.liquidity = r.liquidity ∧ r'.ticks = r.ticks) ∨
  (p' ≠ pNext ∧ r'.liquidity = r.liquidity ∧ r'.ticks = r.ticks ∧
    (p' ≠ r.sqrtPrice → getTickAtSqrtPrice p' = some r'.tick) ∧
    (p' = r.sqrtPrice → r'.tick = r.tick))

theorem swapStep_spec {s : Pool K} {q : SwapParams} {pf sf : Nat} {r r' : SwapRun}
    (h : swapStep s q pf sf r = some r') :
    ∃ tn init pNext st,
      TickBitmap.nextInitializedTickWithinOneWord s.bitmapWord r.tick s.tickSpacing q.zeroForOne
        = (tn, init) ∧
      getSqrtPriceAtTick (clampTick tn) = some pNext ∧
      computeSwapStep r.sqrtPrice (getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit)
        r.liquidity r.remaining sf = some st ∧
      r'.sqrtPrice = st.sqrtPriceNext ∧
      r'.feeGrowth = r.feeGrowth
        + stepGrowth (subW st.feeAmount (protocolPart pf sf st.amountIn st.feeAmount)) r.liquidity ∧
      r'.amountToProtocol = addW r.amountToProtocol (protocolPart pf sf st.amountIn st.feeAmount) ∧
      (∃ cr, r'.steps = ⟨r.tick, r.sqrtPrice, st.sqrtPriceNext, r.liquidity, st.amountIn,
          st.amountOut, st.feeAmount, protocolPart pf sf st.amountIn st.feeAmount,
          stepGrowth (subW st.feeAmount (protocolPart pf sf st.amountIn st.feeAmount)) r.liquidity,
          cr⟩ :: r.steps) ∧
      AmountStep q st r r' ∧
      TickStep s q.zeroForOne r r' tn init pNext st.sqrtPriceNext := by
  rcases hN : TickBitmap.nextInitializedTickWithinOneWord s.bitmapWord r.tick
    s.tickSpacing q.zeroForOne with ⟨tn, init⟩
  unfold swapStep at h
  dsimp only at h
  rw [hN] at h
  dsimp only at h
  have hc : (if tn ≤ -887272 then -887272 else if 887272 ≤ tn then 887272 else tn)
    = clampTick tn := rfl
  rw [hc] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨pNext, hp, st, hst, h⟩ := h
  refine ⟨tn, init, pNext, st, rfl, hp, hst, ?_⟩
  clear hp hst hN hc
  have hG : (if 0 < r.liquidity then growthCredit (subW st.feeAmount
      (protocolPart pf sf st.amountIn st.feeAmount)) r.liquidity else 0)
      = stepGrowth (subW st.feeAmount (protocolPart pf sf st.amountIn st.feeAmount)) r.liquidity :=
    rfl
  rw [hG] at h
  generalize stepGrowth (subW st.feeAmount (protocolPart pf sf st.amountIn st.feeAmount))
    r.liquidity = G at h ⊢
  generalize protocolPart pf sf st.amountIn st.feeAmount = D at h ⊢
  unfold AmountStep TickStep crossedTick
  by_cases hpos : 0 < q.amountSpecified
  · rw [if_pos hpos] at h
    simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at h
    obtain ⟨o, ho, paid, hpaid, paid', hpaid', calcd, hcalcd, h⟩ := h
    have AMT := (⟨fun _ => ⟨o, paid, paid', ho, rfl, hpaid, hpaid', hcalcd⟩,
      fun h' => absurd hpos h'⟩ : (0 < q.amountSpecified → ∃ o' paid paid',
        toInt256 st.amountOut = some o' ∧ wrapI 256 (r.remaining - o) = wrapI 256 (r.remaining - o') ∧
        checkedAddW st.amountIn st.feeAmount = some paid ∧ toInt256 paid = some paid' ∧
        checkedI 256 (r.calculated - paid') = some calcd) ∧
      (¬ 0 < q.amountSpecified → ∃ paid o', toInt256 (addW st.amountIn st.feeAmount) = some paid ∧
        wrapI 256 (r.remaining - o) = wrapI 256 (r.remaining + paid) ∧
        toInt256 st.amountOut = some o' ∧ checkedI 256 (r.calculated + o') = some calcd))
    clear ho hpaid hpaid' hcalcd
    by_cases hc : st.sqrtPriceNext = pNext
    · rw [if_pos hc] at h
      cases init
      · simp only [Bool.false_eq_true, ite_false, Option.bind_eq_some_iff, Option.some.injEq,
          exists_eq_left'] at h
        subst h
        exact ⟨rfl, rfl, rfl, ⟨none, rfl⟩, AMT, Or.inr (Or.inl ⟨hc, rfl, rfl, rfl, rfl⟩)⟩
      · simp only [ite_true, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at h
        obtain ⟨liq, hliq, h⟩ := h
        subst h
        exact ⟨rfl, rfl, rfl, ⟨_, rfl⟩, AMT, Or.inl ⟨hc, rfl, rfl, hliq, rfl⟩⟩
    · rw [if_neg hc] at h
      by_cases hm : st.sqrtPriceNext ≠ r.sqrtPrice
      · rw [if_pos hm] at h
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨t, ht, h⟩ := h
        subst h
        exact ⟨rfl, rfl, rfl, ⟨none, rfl⟩, AMT,
          Or.inr (Or.inr ⟨hc, rfl, rfl, fun _ => ht, fun e => absurd e hm⟩)⟩
      · rw [if_neg hm] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, rfl, rfl, ⟨none, rfl⟩, AMT,
          Or.inr (Or.inr ⟨hc, rfl, rfl, fun e => absurd e hm, fun _ => rfl⟩)⟩
  · rw [if_neg hpos] at h
    simp only [Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at h
    obtain ⟨paid, hpaid, o, ho, calcd, hcalcd, h⟩ := h
    have AMT := (⟨fun h' => absurd h' hpos, fun _ => ⟨paid, o, hpaid, rfl, ho, hcalcd⟩⟩ :
      (0 < q.amountSpecified → ∃ o' paid' paid'',
        toInt256 st.amountOut = some o' ∧ wrapI 256 (r.remaining + paid) = wrapI 256 (r.remaining - o') ∧
        checkedAddW st.amountIn st.feeAmount = some paid' ∧ toInt256 paid' = some paid'' ∧
        checkedI 256 (r.calculated - paid'') = some calcd) ∧
      (¬ 0 < q.amountSpecified → ∃ paid' o', toInt256 (addW st.amountIn st.feeAmount) = some paid' ∧
        wrapI 256 (r.remaining + paid) = wrapI 256 (r.remaining + paid') ∧
        toInt256 st.amountOut = some o' ∧ checkedI 256 (r.calculated + o') = some calcd))
    clear ho hpaid hcalcd
    by_cases hc : st.sqrtPriceNext = pNext
    · rw [if_pos hc] at h
      cases init
      · simp only [Bool.false_eq_true, ite_false, Option.bind_eq_some_iff, Option.some.injEq,
          exists_eq_left'] at h
        subst h
        exact ⟨rfl, rfl, rfl, ⟨none, rfl⟩, AMT, Or.inr (Or.inl ⟨hc, rfl, rfl, rfl, rfl⟩)⟩
      · simp only [ite_true, Option.bind_eq_some_iff, Option.some.injEq, exists_eq_left'] at h
        obtain ⟨liq, hliq, h⟩ := h
        subst h
        exact ⟨rfl, rfl, rfl, ⟨_, rfl⟩, AMT, Or.inl ⟨hc, rfl, rfl, hliq, rfl⟩⟩
    · rw [if_neg hc] at h
      by_cases hm : st.sqrtPriceNext ≠ r.sqrtPrice
      · rw [if_pos hm] at h
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨t, ht, h⟩ := h
        subst h
        exact ⟨rfl, rfl, rfl, ⟨none, rfl⟩, AMT,
          Or.inr (Or.inr ⟨hc, rfl, rfl, fun _ => ht, fun e => absurd e hm⟩)⟩
      · rw [if_neg hm] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, rfl, rfl, ⟨none, rfl⟩, AMT,
          Or.inr (Or.inr ⟨hc, rfl, rfl, fun e => absurd e hm, fun _ => rfl⟩)⟩

end Blanc.CL.Model
