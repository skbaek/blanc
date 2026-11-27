import Blanc.CL.Model.SwapLaw

/-!
# The pool operations other than a liquidity change keep the storage facts

`initPool_wellFormed`, `setProtocolFee_wellFormed`, `setLPFee_wellFormed`, `donate_wellFormed`
(a donation is a stretch that does not move the price), and the fee fields' validity
(`FeesValid`) kept by every operation (`*_feesValid`). The swap's `WellFormed` is
`swapWith_law`'s first part; a liquidity change's is `modifyLiquidity_wellFormed`.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath SwapMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-- `WellFormed` reads no fee field. -/
theorem wellFormed_fees {s s' : Pool K} (wf : WellFormed s)
    (e : s' = { s with protocolFee := s'.protocolFee, lpFee := s'.lpFee }) : WellFormed s' := by
  rw [e]
  exact ⟨wf.spacing, wf.price, wf.tickRange, wf.tickPrice, wf.live, wf.range, wf.liquidityLt,
    wf.activeLt, wf.grossLt, wf.active, wf.gross, wf.net, wf.cleared, wf.aligned,
    wf.globalNonneg, wf.snapshot⟩

theorem setProtocolFee_wellFormed {s s' : Pool K} {p : Nat} (wf : WellFormed s) (hv : FeesValid s)
    (h : setProtocolFee s p = some s') : WellFormed s' ∧ FeesValid s' := by
  unfold setProtocolFee at h
  split at h
  · rename_i hc
    rw [Option.some.injEq] at h
    subst h
    exact ⟨wellFormed_fees wf rfl, hc.2.1, hc.2.2, hv.2.2⟩
  · cases h

theorem setLPFee_wellFormed {s s' : Pool K} {f : Nat} (wf : WellFormed s) (hv : FeesValid s)
    (h : setLPFee s f = some s') : WellFormed s' ∧ FeesValid s' := by
  unfold setLPFee at h
  split at h
  · rename_i hc
    rw [Option.some.injEq] at h
    subst h
    exact ⟨wellFormed_fees wf rfl, hv.1, hv.2.1, hc⟩
  · cases h

theorem initPool_wellFormed {keyFee : Nat} {sp : Int} {p : Nat} {s : Pool K}
    (h : initPool keyFee sp p = some s) : WellFormed s ∧ FeesValid s := by
  unfold initPool at h
  split at h
  · cases h
  rename_i hsp
  dsimp only at h
  rcases ht : getTickAtSqrtPrice p with _ | t
  · rw [ht] at h
    by_cases hd : LPFeeLibrary.isDynamicFee keyFee = true
    · rw [if_pos hd] at h; cases h
    · rw [if_neg hd] at h
      by_cases hk : keyFee ≤ LPFeeLibrary.maxLPFee
      · rw [if_pos hk] at h; cases h
      · rw [if_neg hk] at h; cases h
  rw [ht] at h
  obtain ⟨l, hl', h⟩ : ∃ l, l ≤ LPFeeLibrary.maxLPFee ∧ some
      ({ sqrtPrice := p, tick := t, protocolFee := 0, lpFee := l, tickSpacing := sp, liquidity := 0,
         global0 := 0, global1 := 0, ticks := fun _ => default, live := ∅,
         pos := fun _ => default } : Pool K) = some s := by
    by_cases hd : LPFeeLibrary.isDynamicFee keyFee = true
    · rw [if_pos hd] at h
      exact ⟨0, by unfold LPFeeLibrary.maxLPFee; omega, h⟩
    · rw [if_neg hd] at h
      by_cases hk : keyFee ≤ LPFeeLibrary.maxLPFee
      · rw [if_pos hk] at h
        exact ⟨keyFee, hk, h⟩
      · rw [if_neg hk] at h
        cases h
  · rw [Option.some.injEq] at h
    subst h
    obtain ⟨t1, t2, t3, t4⟩ := getTickAtSqrtPrice_spec ht
    have hp : minSqrtPrice ≤ p ∧ p < maxSqrtPrice := by
      unfold getTickAtSqrtPrice at ht
      split at ht
      · assumption
      · cases ht
    have hempty : ∀ k : K, k ∉ (∅ : Finset K) := fun k => Finset.notMem_empty k
    have hsum : ∀ P : K → Prop, ∀ _ : DecidablePred P,
        (∑ k ∈ (∅ : Finset K) with P k, (((default : Position).liquidity : Nat) : Int)) = 0 :=
      fun _ _ => by rw [Finset.filter_empty, Finset.sum_empty]
    refine ⟨⟨by show 1 ≤ sp ∧ sp ≤ 32767; omega, hp, ⟨t1, t2⟩, ⟨t3, le_of_lt t4⟩, fun k => ⟨fun hk => absurd hk (hempty k),
      fun hk => absurd hk (Nat.lt_irrefl 0)⟩, fun k hk => absurd hk (hempty k),
      fun _ => by show (0 : Nat) < 2 ^ 128; norm_num only, by norm_num only,
      fun _ => by show (0 : Nat) < 2 ^ 127; norm_num only, ?_, fun t => ?_,
      fun t => ?_, fun _ _ => rfl, fun _ ht => absurd ht (Nat.lt_irrefl 0), fun i => ?_,
      fun k hk => absurd hk (hempty k)⟩, by norm_num only, by norm_num only, hl'⟩
    · unfold Pool.liqSum; rw [hsum]; rfl
    · unfold Pool.liqSum; rw [hsum, hsum]; rfl
    · unfold Pool.liqSum; rw [hsum, hsum]; rfl
    · unfold Pool.global; split <;> exact le_refl 0

theorem donate_wellFormed {s s' : Pool K} {a0 a1 : Nat} {c : Charge} (wf : WellFormed s)
    (h : donate s a0 a1 = some (s', c)) : WellFormed s' ∧ (FeesValid s → FeesValid s') := by
  unfold donate at h
  split at h
  · cases h
  rw [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨?_, fun hv => hv⟩
  have hS : Stretch s s.sqrtPrice s.tick :=
    stretch_left wf (B := s.tick) (t' := s.tick) wf.tickRange.1 (le_refl _) (le_refl _)
      (fun t h1 h2 => absurd h2 (by omega)) wf.tickPrice.1 (le_refl _)
  have e := afterStretch_wellFormed wf hS wf.price wf.tickRange wf.tickPrice
    (g0 := if 0 < a0 then ((growthCredit a0 s.liquidity : Nat) : Int) else 0)
    (g1 := if 0 < a1 then ((growthCredit a1 s.liquidity : Nat) : Int) else 0)
    (by split <;> omega) (by split <;> omega)
  unfold Pool.afterStretch at e
  by_cases h0 : 0 < a0 <;> by_cases h1 : 0 < a1 <;>
    simp only [h0, h1, ite_true, ite_false, add_zero] at e ⊢ <;> exact e

/-- A swap leaves the fee fields as they were. -/
theorem swapWith_feesValid {s : Pool K} {q : SwapParams} {fuel : Nat} {o : SwapOut K}
    (hv : FeesValid s) (h : swapWith fuel s q = .ok o) : FeesValid o.pool := by
  by_cases h0 : q.amountSpecified = 0
  · unfold swapWith at h
    rcases hf : swapFees s.protocolFee q.zeroForOne s.lpFee q.lpFeeOverride with _ | ⟨pf, lp, sf⟩
    · rw [hf] at h; cases h
    rw [hf] at h
    dsimp only at h
    by_cases h1 : maxSwapFee ≤ sf ∧ 0 < q.amountSpecified
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1, if_pos h0] at h
    cases h
    exact hv
  obtain ⟨-, -, -, rf, -, -, -, hpool, -⟩ := swapWith_ok h0 h
  rw [hpool]
  exact hv

end Blanc.CL.Model
