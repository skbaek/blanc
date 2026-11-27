import Blanc.CL.Swap
import Blanc.CL.TickMathBracket

/-!
# The swap's fuel suffices

`Pool.swap`'s loop ends in the contract because every step that does not end it crosses the next
tick in the swap's direction: a step that stops short of its target uses up the remaining amount,
and a step that reaches its target either reaches the price limit or reaches the next tick's
price. The stored tick therefore moves strictly, within `[MIN_TICK − 1, MAX_TICK]`, so at most
`2 · 887272 + 1` steps do not end the loop.

`swap_ne_outOfFuel` states it for the definition: on a pool whose tick spacing is a positive
`int16` (the contract refuses others at initialisation) and whose stored tick is in
`[MIN_TICK − 1, MAX_TICK]`, with an amount that is an `int256`, `swap` never runs out of fuel.
With `swapWith_mono` (`Blanc/CL/Swap.lean`), its outcome is the outcome for every larger fuel.
-/

namespace Blanc.CL

open SqrtPriceMath SwapMath TickMath

/-! ### The next initialised tick moves in the swap's direction -/

theorem lsbGo_le : ∀ n x, BitMath.lsbGo n x ≤ n
  | 0, _ => Nat.le_refl 0
  | n + 1, x => by
    unfold BitMath.lsbGo
    split
    · exact Nat.zero_le _
    · have := lsbGo_le n (x / 2); omega

theorem wrapI24_of_bounds {x : Int} (h1 : -8388608 ≤ x) (h2 : x < 8388608) : wrapI 24 x = x :=
  wrapI_of_inI (by norm_num only) (by unfold InI; norm_num only; omega)

theorem lte_core {t s off : Int} (hs1 : 1 ≤ s) (hs2 : s ≤ 32767) (ht1 : -887273 ≤ t)
    (ht2 : t ≤ 887272) (h0 : 0 ≤ off) (hb : off ≤ t / s % 256) :
    wrapI 24 (wrapI 24 (t / s - off) * s) ≤ t := by
  have hs0 : 0 < s := by omega
  have e1 := Int.mul_ediv_add_emod t s
  have e2 := Int.emod_nonneg t (ne_of_gt hs0)
  have e3 := Int.emod_lt_of_pos t hs0
  generalize t / s = c at *
  generalize t % s = m at *
  have f1 := Int.mul_ediv_add_emod c 256
  have f2 := Int.emod_nonneg c (by norm_num only : (256 : Int) ≠ 0)
  have f3 := Int.emod_lt_of_pos c (by norm_num only : (0 : Int) < 256)
  generalize c / 256 = k at *
  generalize c % 256 = r at *
  have hc1 : -887273 ≤ c := by nlinarith
  have hc2 : c ≤ 887272 := by nlinarith
  rw [wrapI24_of_bounds (x := c - off) (by omega) (by omega)]
  have hsr : s * r ≤ 255 * s := by nlinarith
  have hso : 0 ≤ off * s := by nlinarith
  have hlow : -8388608 ≤ (c - off) * s := by
    have h256 : 256 * k * s ≤ (c - off) * s := by nlinarith
    by_cases hk1 : -1 ≤ k
    · nlinarith
    · have : s * 256 * k ≥ -887273 - 256 * s := by nlinarith
      nlinarith
  have hup : (c - off) * s ≤ t := by nlinarith
  rw [wrapI24_of_bounds hlow (by omega)]
  exact hup

/-- Searching at or below: the tick found is at most the tick searched from. -/
theorem nextInit_lte_le (bm : Int → Nat) {t s : Int} (hs1 : 1 ≤ s) (hs2 : s ≤ 32767)
    (ht1 : -887273 ≤ t) (ht2 : t ≤ 887272) :
    (TickBitmap.nextInitializedTickWithinOneWord bm t s true).1 ≤ t := by
  unfold TickBitmap.nextInitializedTickWithinOneWord TickBitmap.position
  rw [TickBitmap.compress_of_pos t (by omega)]
  simp only [ite_true]
  have f2 := Int.emod_nonneg (t / s) (by norm_num only : (256 : Int) ≠ 0)
  apply lte_core hs1 hs2 ht1 ht2
  · split <;> omega
  · split <;> omega

theorem gt_core {t s off : Int} (hs1 : 1 ≤ s) (hs2 : s ≤ 32767) (ht1 : -887273 ≤ t)
    (ht2 : t ≤ 887272) (h0 : 0 ≤ off) (hb : off ≤ 256 - (t / s + 1) % 256) :
    t < wrapI 24 (wrapI 24 (t / s + 1 + off) * s) := by
  have hs0 : 0 < s := by omega
  have e1 := Int.mul_ediv_add_emod t s
  have e2 := Int.emod_nonneg t (ne_of_gt hs0)
  have e3 := Int.emod_lt_of_pos t hs0
  generalize t / s = c at *
  generalize t % s = m at *
  have f1 := Int.mul_ediv_add_emod (c + 1) 256
  have f2 := Int.emod_nonneg (c + 1) (by norm_num only : (256 : Int) ≠ 0)
  have f3 := Int.emod_lt_of_pos (c + 1) (by norm_num only : (0 : Int) < 256)
  generalize (c + 1) / 256 = k at *
  generalize (c + 1) % 256 = r at *
  have hc1 : -887273 ≤ c := by nlinarith
  have hc2 : c ≤ 887272 := by nlinarith
  rw [wrapI24_of_bounds (x := c + 1 + off) (by omega) (by omega)]
  have hso : 0 ≤ off * s := by nlinarith
  have hlow : t < (c + 1 + off) * s := by nlinarith
  have hup : (c + 1 + off) * s < 8388608 := by
    have h256 : (c + 1 + off) * s ≤ (256 * k + 256) * s := by nlinarith
    by_cases hk1 : k ≤ 0
    · nlinarith
    · have : 255 * s ≤ s * c := by nlinarith
      nlinarith
  rw [wrapI24_of_bounds (by omega) hup]
  exact hlow

/-- Searching above: the tick found is above the tick searched from. -/
theorem nextInit_gt_lt (bm : Int → Nat) {t s : Int} (hs1 : 1 ≤ s) (hs2 : s ≤ 32767)
    (ht1 : -887273 ≤ t) (ht2 : t ≤ 887272) :
    t < (TickBitmap.nextInitializedTickWithinOneWord bm t s false).1 := by
  unfold TickBitmap.nextInitializedTickWithinOneWord TickBitmap.position
  rw [TickBitmap.compress_of_pos t (by omega)]
  have hs0 : 0 < s := by omega
  have e1 := Int.mul_ediv_add_emod t s
  have e2 := Int.emod_nonneg t (ne_of_gt hs0)
  have e3 := Int.emod_lt_of_pos t hs0
  have hc1 : -887273 ≤ t / s := by nlinarith
  have hc2 : t / s ≤ 887272 := by nlinarith
  simp only [Bool.false_eq_true, ite_false]
  rw [wrapI24_of_bounds (x := t / s + 1) (by omega) (by omega)]
  have f2 := Int.emod_nonneg (t / s + 1) (by norm_num only : (256 : Int) ≠ 0)
  have f3 := Int.emod_lt_of_pos (t / s + 1) (by norm_num only : (0 : Int) < 256)
  apply gt_core hs1 hs2 ht1 ht2
  · split <;> omega
  · split
    · refine le_trans (Int.ofNat_le.mpr (Nat.sub_le_sub_right (lsbGo_le 256 _) _)) ?_
      omega
    · omega

/-! ### A step either reaches its target or uses up the amount -/

/-- A step that returns, at a fee of at most 100%: an exact input pays at most the remaining
budget (input plus fee) and either reaches its target or pays exactly the budget; an exact output
pays out at most the remaining amount and either reaches its target or pays out exactly it. -/
theorem computeSwapStep_spec {p tg L fee : Nat} {a : Int} {r : StepResult}
    (hfee : fee ≤ maxSwapFee) (h : computeSwapStep p tg L a fee = some r) :
    (a < 0 → r.amountIn + r.feeAmount ≤ wrapU 256 (-a) ∧
        (r.sqrtPriceNext = tg ∨ r.amountIn + r.feeAmount = wrapU 256 (-a))) ∧
    (0 ≤ a → r.amountOut ≤ a.toNat ∧ (r.sqrtPriceNext = tg ∨ r.amountOut = a.toNat)) := by
  have hmax : maxSwapFee = 1000000 := rfl
  have hsub : subW maxSwapFee fee = maxSwapFee - fee := subW_of_le hfee (by rw [hmax]; norm_num only)
  have hA := wrapU_lt 256 (-a)
  unfold computeSwapStep at h
  by_cases ha : a < 0
  · refine ⟨fun _ => ?_, fun h' => absurd h' (by omega)⟩
    simp only [ha, ite_true] at h
    split at h
    · cases h
    · rename_i lessFee hmd
      have hb := FullMath.mulDiv_bounds hmd
      rw [hsub] at hb
      generalize wrapU 256 (-a) = A at *
      have hlA : lessFee ≤ A := by
        have : maxSwapFee * lessFee ≤ A * maxSwapFee := le_trans hb.1 (Nat.mul_le_mul_left _ (by omega))
        rw [hmax] at this; omega
      split at h
      · cases h
      · rename_i ainT _
        split at h
        · cases h
        · rename_i next amountIn fe hre
          obtain ⟨o, -, rfl⟩ := Option.map_eq_some_iff.mp h
          split at hre
          · rename_i hle
            split at hre
            · rename_i hf
              simp only [Option.some.injEq, Prod.mk.injEq] at hre
              obtain ⟨rfl, rfl, rfl⟩ := hre
              rw [hf, Nat.sub_self, Nat.mul_zero] at hb
              have : lessFee = 0 := by rw [hmax] at hb; omega
              refine ⟨?_, Or.inl rfl⟩
              show ainT + ainT ≤ A
              omega
            · rename_i hf
              obtain ⟨f, hmu, hf'⟩ := Option.map_eq_some_iff.mp hre
              simp only [Prod.mk.injEq] at hf'
              obtain ⟨rfl, rfl, rfl⟩ := hf'
              rw [hsub] at hmu
              have hc := FullMath.mulDivRoundingUp_bounds hmu
              have hD : 0 < maxSwapFee - fee := by omega
              refine ⟨?_, Or.inl rfl⟩
              rw [hmax] at hb hc hD
              have h1 : ainT * 1000000 ≤ A * (1000000 - fee) := by nlinarith
              have h2 : (ainT + f) * (1000000 - fee) < (A + 1) * (1000000 - fee) := by
                have e : ainT * fee + ainT * (1000000 - fee) = ainT * 1000000 := by
                  rw [← Nat.mul_add]; congr 1; omega
                nlinarith
              exact Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right h2)
          · obtain ⟨n', -, hf⟩ := Option.map_eq_some_iff.mp hre
            simp only [Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl, rfl⟩ := hf
            have : subW A lessFee = A - lessFee := subW_of_le hlA hA
            simp only [this]
            exact ⟨by omega, Or.inr (by omega)⟩
  · refine ⟨fun h' => absurd h' ha, fun _ => ?_⟩
    simp only [ha, ite_false] at h
    split at h
    · cases h
    · rename_i outT _
      split at h
      · cases h
      · rename_i next amountOut hre
        split at h
        · cases h
        · rename_i amountIn _
          obtain ⟨f, -, rfl⟩ := Option.map_eq_some_iff.mp h
          split at hre
          · rename_i hge
            simp only [Option.some.injEq, Prod.mk.injEq] at hre
            obtain ⟨rfl, rfl⟩ := hre
            exact ⟨hge, Or.inl rfl⟩
          · obtain ⟨n', -, hf⟩ := Option.map_eq_some_iff.mp hre
            simp only [Prod.mk.injEq] at hf
            obtain ⟨rfl, rfl⟩ := hf
            exact ⟨le_refl _, Or.inr rfl⟩

/-! ### Each step that does not end the loop crosses a tick -/

/-- What the loop keeps while it runs: the stored tick in `[MIN_TICK − 1, MAX_TICK]`, the
remaining amount an `int256` of the swap's kind (never past zero). -/
structure FuelInv (q : SwapParams) (s : SwapState) : Prop where
  tick_lo : -887273 ≤ s.tick
  tick_hi : s.tick ≤ 887272
  rem_lo : -2 ^ 255 ≤ s.remaining
  rem_hi : s.remaining < 2 ^ 255
  out_nonneg : 0 < q.amountSpecified → 0 ≤ s.remaining
  in_nonpos : ¬0 < q.amountSpecified → s.remaining ≤ 0

/-- The distance the stored tick can still move in the swap's direction. -/
def fuelMeasure (q : SwapParams) (s : SwapState) : Nat :=
  if q.zeroForOne then (s.tick + 887273).toNat else (887272 - s.tick).toNat

/-- The tick a step aims at: the next initialised tick within one word, clamped to the tick
domain (the `let` of `swapStep`). -/
def stepTickNext (v : PoolView) (q : SwapParams) (s : SwapState) : Int :=
  let t := (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing
    q.zeroForOne).1
  if t ≤ -887272 then -887272 else if 887272 ≤ t then 887272 else t

/-- What a step that returns is made of: the next tick's price, the step's result, the remaining
amount it leaves, its price, and the stored tick when it reaches the next tick's price. -/
theorem swapStep_shape {v : PoolView} {q : SwapParams} {pf sf : Nat} {s s' : SwapState}
    (h : swapStep v q pf sf s = some s') :
    ∃ pNext r, getSqrtPriceAtTick (stepTickNext v q s) = some pNext ∧
      computeSwapStep s.sqrtPrice (getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit)
        s.liquidity s.remaining sf = some r ∧
      s'.sqrtPrice = r.sqrtPriceNext ∧
      (0 < q.amountSpecified → ∃ o, toInt256 r.amountOut = some o ∧
        s'.remaining = wrapI 256 (s.remaining - o)) ∧
      (¬0 < q.amountSpecified → ∃ o, toInt256 (addW r.amountIn r.feeAmount) = some o ∧
        s'.remaining = wrapI 256 (s.remaining + o)) ∧
      (r.sqrtPriceNext = pNext →
        s'.tick = if q.zeroForOne then wrapI 24 (stepTickNext v q s - 1) else stepTickNext v q s) := by
  unfold swapStep at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at h
  obtain ⟨pNext, hp, r, hr, h⟩ := h
  refine ⟨pNext, r, hp, hr, ?_⟩
  by_cases hpos : 0 < q.amountSpecified
  · rw [ite_eq_left hpos] at h
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨o, ho, paid, -, paid', -, calcd, -, x, rfl, h⟩ := h
    by_cases hc : r.sqrtPriceNext = pNext
    · rw [ite_eq_left hc] at h
      by_cases hini : (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing
          q.zeroForOne).2 = true
      · rw [ite_eq_left hini] at h
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, -, _, rfl, rfl⟩ := h
        exact ⟨rfl, fun _ => ⟨o, ho, rfl⟩, fun h' => absurd hpos h', fun _ => rfl⟩
      · rw [ite_eq_right hini] at h
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        exact ⟨rfl, fun _ => ⟨o, ho, rfl⟩, fun h' => absurd hpos h', fun _ => rfl⟩
    · rw [ite_eq_right hc] at h
      by_cases hmv : r.sqrtPriceNext ≠ s.sqrtPrice
      · rw [ite_eq_left hmv] at h
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, -, rfl⟩ := h
        exact ⟨rfl, fun _ => ⟨o, ho, rfl⟩, fun h' => absurd hpos h', fun h' => absurd h' hc⟩
      · rw [ite_eq_right hmv] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, fun _ => ⟨o, ho, rfl⟩, fun h' => absurd hpos h', fun h' => absurd h' hc⟩
  · rw [ite_eq_right hpos] at h
    simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨o, ho, amtOut, -, calcd, -, x, rfl, h⟩ := h
    by_cases hc : r.sqrtPriceNext = pNext
    · rw [ite_eq_left hc] at h
      by_cases hini : (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing
          q.zeroForOne).2 = true
      · rw [ite_eq_left hini] at h
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, -, _, rfl, rfl⟩ := h
        exact ⟨rfl, fun h' => absurd h' hpos, fun _ => ⟨o, ho, rfl⟩, fun _ => rfl⟩
      · rw [ite_eq_right hini] at h
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, rfl, rfl⟩ := h
        exact ⟨rfl, fun h' => absurd h' hpos, fun _ => ⟨o, ho, rfl⟩, fun _ => rfl⟩
    · rw [ite_eq_right hc] at h
      by_cases hmv : r.sqrtPriceNext ≠ s.sqrtPrice
      · rw [ite_eq_left hmv] at h
        simp only [Option.bind_eq_some_iff, Option.some.injEq] at h
        obtain ⟨_, -, rfl⟩ := h
        exact ⟨rfl, fun h' => absurd h' hpos, fun _ => ⟨o, ho, rfl⟩, fun h' => absurd h' hc⟩
      · rw [ite_eq_right hmv] at h
        simp only [Option.some.injEq] at h
        subst h
        exact ⟨rfl, fun h' => absurd h' hpos, fun _ => ⟨o, ho, rfl⟩, fun h' => absurd h' hc⟩

theorem swapStep_progress {v : PoolView} {q : SwapParams} {pf sf : Nat} {s s' : SwapState}
    (hs1 : 1 ≤ v.tickSpacing) (hs2 : v.tickSpacing ≤ 32767) (hsf : sf ≤ maxSwapFee)
    (hlim : if q.zeroForOne then minSqrtPrice < q.sqrtPriceLimit
      else q.sqrtPriceLimit < maxSqrtPrice)
    (hi : FuelInv q s) (hne : ¬(s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit))
    (h : swapStep v q pf sf s = some s') :
    (s'.remaining = 0 ∨ s'.sqrtPrice = q.sqrtPriceLimit) ∨
      (FuelInv q s' ∧ fuelMeasure q s' < fuelMeasure q s) := by
  obtain ⟨pNext, r, hp, hr, hpr, hout, hin, htick⟩ := swapStep_shape h
  have hrs := computeSwapStep_spec hsf hr
  have hne1 : s.remaining ≠ 0 := fun e => hne (Or.inl e)
  have hi1 := hi.rem_lo
  have hi2 := hi.rem_hi
  -- the remaining amount after the step, and whether the step reached its target
  have hrem : -2 ^ 255 ≤ s'.remaining ∧ s'.remaining < 2 ^ 255 ∧
      (0 < q.amountSpecified → 0 ≤ s'.remaining) ∧ (¬0 < q.amountSpecified → s'.remaining ≤ 0) ∧
      (s'.remaining = 0 ∨
        r.sqrtPriceNext = getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit) := by
    by_cases hpos : 0 < q.amountSpecified
    · have h0 : 0 < s.remaining := by have := hi.out_nonneg hpos; omega
      obtain ⟨o, ho, he⟩ := hout hpos
      obtain ⟨hle, hor⟩ := hrs.2 (by omega)
      have hoe : o = r.amountOut := by
        unfold toInt256 at ho; split at ho
        · exact (Option.some.inj ho).symm
        · cases ho
      subst hoe
      rw [wrapI_of_inI (by norm_num only) (by unfold InI; norm_num only; omega)] at he
      refine ⟨by omega, by omega, fun _ => by omega, fun h' => absurd hpos h', ?_⟩
      rcases hor with hor | hor
      · exact Or.inr hor
      · exact Or.inl (by omega)
    · have h0 : s.remaining < 0 := by have := hi.in_nonpos hpos; omega
      obtain ⟨o, ho, he⟩ := hin hpos
      obtain ⟨hle, hor⟩ := hrs.1 h0
      have hA := wrapU_emod 256 (-s.remaining)
      have hA' : (wrapU 256 (-s.remaining) : Int) = -s.remaining := by rw [hA]; omega
      have hadd : addW r.amountIn r.feeAmount = r.amountIn + r.feeAmount := by
        unfold addW; have := wrapU_lt 256 (-s.remaining); omega
      have hoe : o = r.amountIn + r.feeAmount := by
        unfold toInt256 at ho; split at ho
        · rw [hadd] at ho; exact (Option.some.inj ho).symm
        · cases ho
      subst hoe
      rw [wrapI_of_inI (by norm_num only) (by unfold InI; norm_num only; omega)] at he
      refine ⟨by omega, by omega, fun h' => absurd h' hpos, fun _ => by omega, ?_⟩
      rcases hor with hor | hor
      · exact Or.inr hor
      · exact Or.inl (by omega)
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hrem
  by_cases hend : s'.remaining = 0 ∨ s'.sqrtPrice = q.sqrtPriceLimit
  · exact Or.inl hend
  right
  have htg : r.sqrtPriceNext = getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit := by
    rcases hr5 with e | e
    · exact absurd (Or.inl e) hend
    · exact e
  have hnl : r.sqrtPriceNext ≠ q.sqrtPriceLimit := fun e => hend (Or.inr (hpr.trans e))
  have hat : r.sqrtPriceNext = pNext := by
    rw [htg] at hnl ⊢
    unfold getSqrtPriceTarget at hnl ⊢
    split
    · rfl
    · rename_i hc; rw [ite_eq_right hc] at hnl; exact absurd rfl hnl
  have hcond : (decide (pNext < q.sqrtPriceLimit) != q.zeroForOne) = true := by
    rw [hat] at htg; unfold getSqrtPriceTarget at htg hnl
    by_contra hc
    rw [ite_eq_right hc] at htg; rw [hat] at hnl; exact hnl htg
  have hti := htick hat
  have hmin := sqrtPriceAtTick_minTick
  have hmax := sqrtPriceAtTick_maxTick
  have hT : stepTickNext v q s = (if (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick
      v.tickSpacing q.zeroForOne).1 ≤ -887272 then -887272 else if 887272 ≤
      (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing q.zeroForOne).1
      then 887272 else (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing
      q.zeroForOne).1) := rfl
  generalize stepTickNext v q s = T at hp hti hT
  have ht1 := hi.tick_lo
  have ht2 := hi.tick_hi
  have hinv : ∀ t, -887273 ≤ t → t ≤ 887272 → s'.tick = t → FuelInv q s' := fun t h1 h2 e =>
    ⟨by omega, by omega, hr1, hr2, hr3, hr4⟩
  cases hz : q.zeroForOne with
  | true =>
    rw [hz] at hti hT hcond hlim
    have hN := nextInit_lte_le v.bitmap hs1 hs2 ht1 ht2
    generalize (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing true).1 = N
      at hN hT
    simp only [ite_true] at hti hlim
    have hpl : q.sqrtPriceLimit < pNext := by
      have : ¬pNext < q.sqrtPriceLimit := by simpa only [not_lt, Bool.bne_true,
        Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not] using hcond
      have : pNext ≠ q.sqrtPriceLimit := by rw [← hat]; exact hnl
      omega
    have hN1 : -887272 < N := by
      by_contra hc
      rw [ite_eq_left (by omega)] at hT
      subst hT
      rw [getSqrtPriceAtTick_some (le_refl _) (by norm_num only), hmin] at hp
      cases hp; omega
    have hTN : -887272 < T ∧ T ≤ s.tick := by
      rw [hT, ite_eq_right (by omega)]; split <;> omega
    rw [wrapI24_of_bounds (by omega) (by omega)] at hti
    refine ⟨hinv _ (by omega) (by omega) hti, ?_⟩
    unfold fuelMeasure; rw [hz, hti]; simp only [ite_true]; omega
  | false =>
    rw [hz] at hti hT hcond hlim
    have hN := nextInit_gt_lt v.bitmap hs1 hs2 ht1 ht2
    generalize (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing false).1 = N
      at hN hT
    simp only [Bool.false_eq_true, ite_false] at hti hlim
    have hpl : pNext < q.sqrtPriceLimit := by simpa only [Bool.bne_false, decide_eq_true_eq] using
      hcond
    have hN2 : N < 887272 := by
      by_contra hc
      rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hT
      subst hT
      rw [getSqrtPriceAtTick_some (by norm_num only) (le_refl _), hmax] at hp
      cases hp; omega
    have hTN : s.tick < T ∧ T < 887272 := by
      rw [hT]; split
      · omega
      · rw [ite_eq_right (by omega)]; omega
    refine ⟨hinv _ (by omega) (by omega) hti, ?_⟩
    unfold fuelMeasure; rw [hz, hti]; simp only [Bool.false_eq_true, ite_false]; omega

/-! ### The loop, and the swap -/

theorem swapLoop_ne_outOfFuel {v : PoolView} {q : SwapParams} {pf sf : Nat}
    (hs1 : 1 ≤ v.tickSpacing) (hs2 : v.tickSpacing ≤ 32767) (hsf : sf ≤ maxSwapFee)
    (hlim : if q.zeroForOne then minSqrtPrice < q.sqrtPriceLimit
      else q.sqrtPriceLimit < maxSqrtPrice) :
    ∀ (n : Nat) (s : SwapState), FuelInv q s → fuelMeasure q s < n →
      swapLoop v q pf sf n s ≠ .outOfFuel
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, hi, hm => by
    unfold swapLoop
    by_cases hc : s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit
    · rw [ite_eq_left hc]; intro e; cases e
    · rw [ite_eq_right hc]
      cases hs : swapStep v q pf sf s with
      | none => intro e; cases e
      | some s' =>
        dsimp only
        rcases swapStep_progress hs1 hs2 hsf hlim hi hc hs with hend | ⟨hi', hm'⟩
        · cases n with
          | zero => unfold swapLoop; rw [ite_eq_left hend]; intro e; cases e
          | succ n => unfold swapLoop; rw [ite_eq_left hend]; intro e; cases e
        · exact swapLoop_ne_outOfFuel hs1 hs2 hsf hlim n s' hi' (by omega)

/-- **The default fuel suffices.** On a pool whose tick spacing is a positive `int16` and whose
stored tick is in `[MIN_TICK − 1, MAX_TICK]`, for an `int256` amount and fees in force of at most
100%, `swap` returns or reverts: it never runs out of fuel. By `swapWith_mono` its outcome is
then the outcome for every larger fuel. -/
theorem swap_ne_outOfFuel {v : PoolView} {q : SwapParams}
    (hs1 : 1 ≤ v.tickSpacing) (hs2 : v.tickSpacing ≤ 32767)
    (ht1 : -887273 ≤ v.tick) (ht2 : v.tick ≤ 887272)
    (ha1 : -2 ^ 255 ≤ q.amountSpecified) (ha2 : q.amountSpecified < 2 ^ 255)
    (hfee : ∀ pf lp sf, swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride
      = some (pf, lp, sf) → sf ≤ maxSwapFee) :
    swap v q ≠ .outOfFuel := by
  unfold swap swapWith
  split
  · intro e; cases e
  · rename_i pf lp sf hf
    have hsf := hfee pf lp sf hf
    split
    · intro e; cases e
    · split
      · intro e; cases e
      · rename_i h0
        split
        · intro e; cases e
        · rename_i h3
          split
          · intro e; cases e
          · rename_i h4
            have hlim : if q.zeroForOne then minSqrtPrice < q.sqrtPriceLimit
                else q.sqrtPriceLimit < maxSqrtPrice := by
              cases hz : q.zeroForOne
              · simp only [hz, Bool.not_false, true_and, not_or, not_le] at h4
                simp only [Bool.false_eq_true, ite_false]; exact h4.2
              · simp only [hz, true_and, not_or, not_le] at h3
                simp only [ite_true]; exact h3.2
            have hloop := swapLoop_ne_outOfFuel (pf := pf) hs1 hs2 hsf hlim swapFuel
              (SwapState.mk q.amountSpecified 0 v.sqrtPrice v.tick v.liquidity
                (if q.zeroForOne then v.feeGrowthGlobal0 else v.feeGrowthGlobal1) 0 v.ticks [])
              ⟨ht1, ht2, ha1, ha2, fun h => by simp only; omega, fun h => by simp only; omega⟩
              (by unfold fuelMeasure swapFuel; split <;> simp only <;> omega)
            generalize (if q.zeroForOne then v.feeGrowthGlobal0 else v.feeGrowthGlobal1) = fg
              at hloop ⊢
            dsimp only
            split
            · intro e; cases e
            · rename_i heq; exact absurd heq hloop
            · split
              · intro e; cases e
              · intro e; cases e

end Blanc.CL
