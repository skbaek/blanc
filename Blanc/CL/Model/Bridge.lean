import Blanc.CL.Model.State
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fact (ii): the claims the contract computes are bounded by the potential

`claims_le_potential`: at a well-formed state, for storage that refines it, the claims the
contract computes (`Store.claim`: principal rounded down at the stored price and tick, fees
rounded down on the wrapped counters), summed over **any** list of distinct positions, are at
most the exact potential. A position outside the live set has no liquidity and claims nothing.

Two lemmas here belong with the arithmetic in `Blanc/CL` and are hoisting candidates:
`principalExact_eq_principalAt` (under the stored tick–price agreement, the contract's case split
on the stored tick is the price-only clamp) and `feesOwed_le_feesExact` (the wrapped, floored
fees are at most the exact unwrapped fees whenever the unwrapped difference is nonnegative, with
no bound on its size: a wrapped difference is at most the unwrapped one).
-/

namespace Blanc.CL.Model


open TickMath SqrtPriceMath PositionKey

/-! ### Hoisting candidates -/

private theorem sqrtPriceAtTick_le {s t : Int} (hs : -887272 ≤ s) (hst : s ≤ t)
    (ht : t ≤ 887272) : sqrtPriceAtTick s ≤ sqrtPriceAtTick t := by
  rcases lt_or_eq_of_le hst with h | h
  · exact Nat.le_of_lt (sqrtPriceAtTick_lt hs h ht)
  · rw [h]

private theorem amount0Exact_self (L a : Nat) : amount0Exact L a a = 0 := by
  unfold amount0Exact
  rw [Nat.max_self, Nat.min_self, Nat.sub_self, Nat.mul_zero, Nat.cast_zero, zero_div]

private theorem amount1Exact_self (L a : Nat) : amount1Exact L a a = 0 := by
  unfold amount1Exact
  rw [Nat.max_self, Nat.min_self, Nat.sub_self, Nat.mul_zero, Nat.cast_zero, zero_div]

/-- **The contract's principal case split is the price clamp**, when the stored tick and price
agree (the upper end included) and the range is valid. -/
theorem principalExact_eq_principalAt (i : Fin 2) (L : Nat) {lo hi tick : Int} {sqrtP : Nat}
    (hck : checkTicks lo hi) (ht1 : -887272 ≤ tick) (ht2 : tick < 887272)
    (hp1 : sqrtPriceAtTick tick ≤ sqrtP) (hp2 : sqrtP ≤ sqrtPriceAtTick (tick + 1)) :
    principalExact i L lo hi sqrtP tick = principalAt i L lo hi sqrtP := by
  obtain ⟨hlh, hlo, hhi⟩ := hck
  have hlh' := sqrtPriceAtTick_le hlo (Int.le_of_lt hlh) hhi
  unfold principalExact principalAt
  dsimp only
  by_cases h1 : tick < lo
  · have : sqrtP ≤ sqrtPriceAtTick lo :=
      hp2.trans (sqrtPriceAtTick_le (by omega) (by omega) (by omega))
    have hc : min (max sqrtP (sqrtPriceAtTick lo)) (sqrtPriceAtTick hi) = sqrtPriceAtTick lo := by
      rw [Nat.max_eq_right this, Nat.min_eq_left hlh']
    rw [hc]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_pos hi0, if_pos h1]
    · rw [if_neg hi0, if_neg hi0, if_pos h1, amount1Exact_self]
  by_cases h2 : tick < hi
  · have a1 : sqrtPriceAtTick lo ≤ sqrtP :=
      (sqrtPriceAtTick_le hlo (by omega) (by omega)).trans hp1
    have a2 : sqrtP ≤ sqrtPriceAtTick hi :=
      hp2.trans (sqrtPriceAtTick_le (by omega) (by omega) hhi)
    have hc : min (max sqrtP (sqrtPriceAtTick lo)) (sqrtPriceAtTick hi) = sqrtP := by
      rw [Nat.max_eq_left a1, Nat.min_eq_left a2]
    rw [hc]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_pos hi0, if_neg h1, if_pos h2]
    · rw [if_neg hi0, if_neg hi0, if_neg h1, if_pos h2]
  · have a1 : sqrtPriceAtTick hi ≤ sqrtP :=
      (sqrtPriceAtTick_le (by omega) (by omega) (by omega)).trans hp1
    have hc : min (max sqrtP (sqrtPriceAtTick lo)) (sqrtPriceAtTick hi) = sqrtPriceAtTick hi := by
      rw [Nat.min_eq_right (a1.trans (Nat.le_max_left _ _))]
    rw [hc]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_pos hi0, if_neg h1, if_neg h2, amount0Exact_self]
    · rw [if_neg hi0, if_neg hi0, if_neg h1, if_neg h2]

/-- **Wrapped, floored fees are at most the exact fees**, whenever the unwrapped difference is
nonnegative (no upper bound: more than a word of growth makes the contract under-pay). -/
theorem feesOwed_le_feesExact {inside last : Nat} {insideU lastU : Int} (L : Nat)
    (hi : (inside : Int) = insideU % 2 ^ 256) (hl : (last : Int) = lastU % 2 ^ 256)
    (h0 : lastU ≤ insideU) :
    (feesOwed inside last L : ℚ) ≤ feesExact insideU lastU L := by
  have hw : subW inside last = (insideU - lastU).toNat % 2 ^ 256 := by
    unfold subW wrapU
    have : ((inside : Int) - last) % 2 ^ 256 = (insideU - lastU) % 2 ^ 256 := by
      rw [hi, hl]; omega
    rw [this]
    omega
  have hle : subW inside last ≤ (insideU - lastU).toNat := by rw [hw]; exact Nat.mod_le _ _
  unfold feesOwed feesExact
  rw [le_div_iff₀ (by positivity)]
  have hc : (((insideU - lastU).toNat : Nat) : ℚ) = ((insideU - lastU : Int) : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  calc ((subW inside last * L / 2 ^ 128 : Nat) : ℚ) * 2 ^ 128
      = ((subW inside last * L / 2 ^ 128 * 2 ^ 128 : Nat) : ℚ) := by push_cast; ring
    _ ≤ ((subW inside last * L : Nat) : ℚ) := by exact_mod_cast Nat.div_mul_le_self _ _
    _ ≤ (((insideU - lastU).toNat * L : Nat) : ℚ) := by
        exact_mod_cast Nat.mul_le_mul_right L hle
    _ = ((insideU - lastU : Int) : ℚ) * L := by rw [Nat.cast_mul, hc]

/-! ### Each position's claim and term -/

variable {K : Type} [PositionKey K] [DecidableEq K]

theorem principalAt_nonneg (i : Fin 2) (L : Nat) (lo hi : Int) (sqrtP : Nat) :
    0 ≤ principalAt i L lo hi sqrtP := by
  unfold principalAt amount0Exact amount1Exact
  dsimp only
  split <;> exact div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- A live position's term of the potential is nonnegative. -/
theorem Pool.value_nonneg {s : Pool K} (wf : WellFormed s) {k : K} (hk : k ∈ s.live)
    (i : Fin 2) : 0 ≤ s.value i k := by
  unfold Pool.value feesExact
  have := wf.snapshot k hk i
  have h1 : (0 : ℚ) ≤ ((s.insideU i (lower k) (upper k) - (s.pos k).last i : Int) : ℚ) := by
    exact_mod_cast (by omega : (0 : Int) ≤ s.insideU i (lower k) (upper k) - (s.pos k).last i)
  have := principalAt_nonneg i (s.pos k).liquidity (lower k) (upper k) s.sqrtPrice
  have : (0 : ℚ) ≤ ((s.insideU i (lower k) (upper k) - (s.pos k).last i : Int) : ℚ) *
      ((s.pos k).liquidity : ℚ) / 2 ^ 128 :=
    div_nonneg (mul_nonneg h1 (Nat.cast_nonneg _)) (by positivity)
  linarith

/-- The stored growth inside a range is the ghost reduced. -/
theorem Refines.inside {st : Store K} {s : Pool K} (R : Refines st s) (i : Fin 2) (lo hi : Int) :
    getFeeGrowthInside st.view.tick lo hi (st.view.feeGrowthGlobal i)
        ((st.view.ticks lo).outside i) ((st.view.ticks hi).outside i)
      = wrapU 256 (s.insideU i lo hi) := by
  rw [R.tick]
  exact getFeeGrowthInside_wrap s.tick lo hi (R.global i) (R.outside lo i) (R.outside hi i)

/-- **A live position's claim is at most its term of the potential.** -/
theorem claim_le_value {st : Store K} {s : Pool K} (wf : WellFormed s) (R : Refines st s)
    {k : K} (hk : k ∈ s.live) (i : Fin 2) : (st.claim i k : ℚ) ≤ s.value i k := by
  unfold Store.claim Pool.value
  dsimp only
  rw [R.inside, R.sqrtPrice, R.tick, R.posLiquidity]
  have hp0 : 0 < s.sqrtPrice := by
    have := wf.price.1; unfold minSqrtPrice at this; omega
  have e1 := principalDown_le_exact i (s.pos k).liquidity (lower k) (upper k) s.tick hp0
  rw [principalExact_eq_principalAt i _ (wf.range k hk) wf.tickRange.1 wf.tickRange.2
    wf.tickPrice.1 wf.tickPrice.2] at e1
  have e2 := feesOwed_le_feesExact (s.pos k).liquidity (wrapU_emod 256 (s.insideU i _ _))
    (R.posLast k i) (wf.snapshot k hk i)
  push_cast
  linarith

/-- A position outside the live set claims nothing. -/
theorem claim_eq_zero {st : Store K} {s : Pool K} (wf : WellFormed s) (R : Refines st s)
    {k : K} (hk : k ∉ s.live) (i : Fin 2) : st.claim i k = 0 := by
  have hL : (s.pos k).liquidity = 0 := by
    have := (wf.live k).not.mp hk; omega
  unfold Store.claim
  dsimp only
  rw [R.posLiquidity, hL]
  unfold principalDown feesOwed amount0Down amount1Down amount0Floor amount1Floor
  dsimp only
  rw [Nat.mul_zero, Nat.zero_div]
  split <;> split <;> (try split) <;>
    simp only [Nat.zero_mul, Nat.zero_div, Nat.add_zero]

/-! ### Fact (ii) -/

/-- **Fact (ii).** At a well-formed state, for any storage that refines it, the claims the
contract computes, summed over any distinct positions, are at most the potential. -/
theorem claims_le_potential {st : Store K} {s : Pool K} (wf : WellFormed s) (R : Refines st s)
    (i : Fin 2) (keys : List K) (distinct : keys.Nodup) :
    (((keys.map (st.claim i)).sum : Nat) : ℚ) ≤ s.potential i := by
  have h1 : (((keys.map (st.claim i)).sum : Nat) : ℚ)
      = ∑ k ∈ keys.toFinset, (st.claim i k : ℚ) := by
    rw [← List.sum_toFinset _ distinct, Nat.cast_sum]
  rw [h1]
  calc ∑ k ∈ keys.toFinset, (st.claim i k : ℚ)
      ≤ ∑ k ∈ keys.toFinset, (if k ∈ s.live then s.value i k else 0) := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hk : k ∈ s.live
        · rw [if_pos hk]; exact claim_le_value wf R hk i
        · rw [if_neg hk, claim_eq_zero wf R hk i, Nat.cast_zero]
    _ = ∑ k ∈ keys.toFinset ∩ s.live, s.value i k := Finset.sum_ite_mem _ _ _
    _ ≤ ∑ k ∈ s.live, s.value i k :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun k hk _ => Pool.value_nonneg wf hk i)
    _ = s.potential i := rfl

end Blanc.CL.Model
