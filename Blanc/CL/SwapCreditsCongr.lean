import Blanc.CL.Swap

/-!
# `Pool.swap` step credits depend only on price, tick, fees, liquidity, bitmap and net liquidity

`swapCredits_congr`: two `PoolView`s that agree on `sqrtPrice`, `tick`, `protocolFee`, `lpFee`,
`liquidity`, `tickSpacing`, `bitmap` and each tick's `liquidityNet` produce the exact same
`swapCredits` outcome, regardless of `feeGrowthGlobal0`, `feeGrowthGlobal1`, `liquidityGross`,
`feeGrowthOutside0`, or `feeGrowthOutside1`.
-/

namespace Blanc.CL

open SqrtPriceMath SwapMath TickMath

/-- Agreement on the swap-loop fields that can affect control flow, liquidity, prices, ticks,
protocol fees, or emitted step credits. -/
private structure SwapStateCreditsAgree (s₁ s₂ : SwapState) : Prop where
  remaining : s₁.remaining = s₂.remaining
  calculated : s₁.calculated = s₂.calculated
  sqrtPrice : s₁.sqrtPrice = s₂.sqrtPrice
  tick : s₁.tick = s₂.tick
  liquidity : s₁.liquidity = s₂.liquidity
  amountToProtocol : s₁.amountToProtocol = s₂.amountToProtocol
  credits : s₁.credits = s₂.credits
  net : ∀ t, (s₁.ticks t).liquidityNet = (s₂.ticks t).liquidityNet

private def OptionRel (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

private def OutcomeRel (R : α → β → Prop) : Outcome α → Outcome β → Prop
  | .ok a, .ok b => R a b
  | .revert, .revert => True
  | .outOfFuel, .outOfFuel => True
  | _, _ => False

private theorem optionRel_bind_same {α β : Type} {R : β → β → Prop} {o : Option α}
    {f g : α → Option β} (h : ∀ a, OptionRel R (f a) (g a)) :
    OptionRel R (o.bind f) (o.bind g) := by
  cases o with
  | none => trivial
  | some a => exact h a

private theorem swapStep_credits_congr {v₁ v₂ : PoolView} (q : SwapParams) (pf sf : Nat)
    (hSp : v₁.tickSpacing = v₂.tickSpacing) (hBm : v₁.bitmap = v₂.bitmap)
    {s₁ s₂ : SwapState} (hs : SwapStateCreditsAgree s₁ s₂) :
    OptionRel SwapStateCreditsAgree (swapStep v₁ q pf sf s₁) (swapStep v₂ q pf sf s₂) := by
  unfold swapStep
  rw [hBm, hSp, hs.tick, hs.sqrtPrice, hs.liquidity, hs.remaining, hs.calculated,
    hs.amountToProtocol, hs.credits]
  dsimp only [Bind.bind]
  generalize (TickBitmap.nextInitializedTickWithinOneWord v₂.bitmap s₂.tick v₂.tickSpacing q.zeroForOne).1 = tn0
  generalize (TickBitmap.nextInitializedTickWithinOneWord v₂.bitmap s₂.tick v₂.tickSpacing q.zeroForOne).2 = init
  generalize (if tn0 ≤ -887272 then -887272 else if 887272 ≤ tn0 then 887272 else tn0) = tickNext
  refine optionRel_bind_same fun pNext => optionRel_bind_same fun r => ?_
  by_cases hpos : 0 < q.amountSpecified
  · rw [ite_eq_left hpos, ite_eq_left hpos]
    refine optionRel_bind_same fun amtOut => optionRel_bind_same fun paid =>
      optionRel_bind_same fun paid => optionRel_bind_same fun calcd => ?_
    dsimp only [Pure.pure, Option.bind]
    by_cases hreach : r.sqrtPriceNext = pNext
    · rw [ite_eq_left hreach, ite_eq_left hreach]
      by_cases hinit : init = true
      · rw [ite_eq_left hinit, ite_eq_left hinit, hs.net tickNext]
        refine optionRel_bind_same fun liq => ?_
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun t => ?_⟩
        dsimp only
        by_cases ht : t = tickNext
        · rw [ite_eq_left ht, ite_eq_left ht]
        · rw [ite_eq_right ht, ite_eq_right ht]; exact hs.net t
      · rw [ite_eq_right hinit, ite_eq_right hinit]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs.net⟩
    · rw [ite_eq_right hreach, ite_eq_right hreach]
      by_cases hmoved : r.sqrtPriceNext ≠ s₂.sqrtPrice
      · rw [ite_eq_left hmoved, ite_eq_left hmoved]
        exact optionRel_bind_same fun t => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs.net⟩
      · rw [ite_eq_right hmoved, ite_eq_right hmoved]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs.net⟩
  · rw [ite_eq_right hpos, ite_eq_right hpos]
    refine optionRel_bind_same fun paid => optionRel_bind_same fun amtOut =>
      optionRel_bind_same fun calcd => ?_
    dsimp only [Pure.pure, Option.bind]
    by_cases hreach : r.sqrtPriceNext = pNext
    · rw [ite_eq_left hreach, ite_eq_left hreach]
      by_cases hinit : init = true
      · rw [ite_eq_left hinit, ite_eq_left hinit, hs.net tickNext]
        refine optionRel_bind_same fun liq => ?_
        refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun t => ?_⟩
        dsimp only
        by_cases ht : t = tickNext
        · rw [ite_eq_left ht, ite_eq_left ht]
        · rw [ite_eq_right ht, ite_eq_right ht]; exact hs.net t
      · rw [ite_eq_right hinit, ite_eq_right hinit]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs.net⟩
    · rw [ite_eq_right hreach, ite_eq_right hreach]
      by_cases hmoved : r.sqrtPriceNext ≠ s₂.sqrtPrice
      · rw [ite_eq_left hmoved, ite_eq_left hmoved]
        exact optionRel_bind_same fun t => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs.net⟩
      · rw [ite_eq_right hmoved, ite_eq_right hmoved]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hs.net⟩

private theorem swapLoop_credits_congr {v₁ v₂ : PoolView} (q : SwapParams) (pf sf : Nat)
    (hSp : v₁.tickSpacing = v₂.tickSpacing) (hBm : v₁.bitmap = v₂.bitmap) :
    ∀ (n : Nat) {s₁ s₂ : SwapState}, SwapStateCreditsAgree s₁ s₂ →
      OutcomeRel SwapStateCreditsAgree (swapLoop v₁ q pf sf n s₁) (swapLoop v₂ q pf sf n s₂)
  | 0, s₁, s₂, hs => by
    unfold swapLoop
    rw [hs.remaining, hs.sqrtPrice]
    split
    · exact hs
    · trivial
  | n + 1, s₁, s₂, hs => by
    unfold swapLoop
    rw [hs.remaining, hs.sqrtPrice]
    split
    · exact hs
    · have hst := swapStep_credits_congr q pf sf hSp hBm hs
      cases h1 : swapStep v₁ q pf sf s₁ with
      | none =>
        cases h2 : swapStep v₂ q pf sf s₂ with
        | none => trivial
        | some _ => rw [h1, h2] at hst; cases hst
      | some a =>
        cases h2 : swapStep v₂ q pf sf s₂ with
        | none => rw [h1, h2] at hst; cases hst
        | some b => rw [h1, h2] at hst; exact swapLoop_credits_congr q pf sf hSp hBm n hst

/-- **`swapCredits` ignores fee-growth counters and `liquidityGross`**: two pool views that agree
on `sqrtPrice`, `tick`, `protocolFee`, `lpFee`, `liquidity`, `tickSpacing`, `bitmap` and each
tick's `liquidityNet` yield the exact same `swapCredits` outcome. -/
theorem swapCredits_congr {v₁ v₂ : PoolView} (q : SwapParams)
    (hPrice : v₁.sqrtPrice = v₂.sqrtPrice)
    (hTick : v₁.tick = v₂.tick)
    (hProto : v₁.protocolFee = v₂.protocolFee)
    (hLp : v₁.lpFee = v₂.lpFee)
    (hLiq : v₁.liquidity = v₂.liquidity)
    (hSp : v₁.tickSpacing = v₂.tickSpacing)
    (hBm : v₁.bitmap = v₂.bitmap)
    (hNet : ∀ t, (v₁.ticks t).liquidityNet = (v₂.ticks t).liquidityNet) :
    swapCredits v₁ q = swapCredits v₂ q := by
  unfold swapCredits swap swapWith
  rw [hProto, hLp, hPrice]
  cases swapFees v₂.protocolFee q.zeroForOne v₂.lpFee q.lpFeeOverride with
  | none => rfl
  | some fees =>
    rcases fees with ⟨pf, lp, sf⟩
    dsimp only
    split
    · rfl
    · split
      · rfl
      · split
        · rfl
        · split
          · rfl
          · let s0₁ : SwapState :=
              { remaining := q.amountSpecified, calculated := 0, sqrtPrice := v₂.sqrtPrice,
                tick := v₁.tick, liquidity := v₁.liquidity,
                feeGrowth := if q.zeroForOne then v₁.feeGrowthGlobal0 else v₁.feeGrowthGlobal1,
                amountToProtocol := 0, ticks := v₁.ticks, credits := [] }
            let s0₂ : SwapState :=
              { remaining := q.amountSpecified, calculated := 0, sqrtPrice := v₂.sqrtPrice,
                tick := v₂.tick, liquidity := v₂.liquidity,
                feeGrowth := if q.zeroForOne then v₂.feeGrowthGlobal0 else v₂.feeGrowthGlobal1,
                amountToProtocol := 0, ticks := v₂.ticks, credits := [] }
            have h0 : SwapStateCreditsAgree s0₁ s0₂ :=
              ⟨rfl, rfl, rfl, hTick, hLiq, rfl, rfl, hNet⟩
            have hloop := swapLoop_credits_congr q pf sf hSp hBm swapFuel h0
            cases h1 : swapLoop v₁ q pf sf swapFuel s0₁ with
            | ok s1 =>
              cases h2 : swapLoop v₂ q pf sf swapFuel s0₂ with
              | ok s2 =>
                rw [h1, h2] at hloop
                dsimp only
                rw [hloop.remaining, hloop.calculated]
                cases (if (q.zeroForOne != decide (q.amountSpecified < 0)) = true then
                    match toInt128 s2.calculated, toInt128 (wrapI 256 (q.amountSpecified - s2.remaining)) with
                    | some a, some b => some (a, b)
                    | _, _ => none
                  else
                    match toInt128 (wrapI 256 (q.amountSpecified - s2.remaining)), toInt128 s2.calculated with
                    | some a, some b => some (a, b)
                    | _, _ => none) with
                | none => rfl
                | some d => simp only [Outcome.map, hloop.credits]
              | revert => rw [h1, h2] at hloop; cases hloop
              | outOfFuel => rw [h1, h2] at hloop; cases hloop
            | revert =>
              cases h2 : swapLoop v₂ q pf sf swapFuel s0₂ with
              | revert => rfl
              | ok _ => rw [h1, h2] at hloop; cases hloop
              | outOfFuel => rw [h1, h2] at hloop; cases hloop
            | outOfFuel =>
              cases h2 : swapLoop v₂ q pf sf swapFuel s0₂ with
              | outOfFuel => rfl
              | ok _ => rw [h1, h2] at hloop; cases hloop
              | revert => rw [h1, h2] at hloop; cases hloop

end Blanc.CL
