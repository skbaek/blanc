import Blanc.CL.Model.State
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Fact (ii): the claims the contract computes are bounded by the potential

`claims_le_potential`: at a well-formed state, for storage that refines it, the claims the
contract computes (`Store.claim`: principal rounded down at the stored price and tick, fees
rounded down on the wrapped counters), summed over **any** list of distinct positions, are at
most the exact potential. A position outside the live set has no liquidity and claims nothing.

Two lemmas used here, `principalExact_eq_principalAt` (under the stored tick–price agreement, the
contract's case split on the stored tick is the price-only clamp) and `feesOwed_le_feesExact` (the
wrapped, floored fees are at most the exact unwrapped fees whenever the unwrapped difference is
nonnegative), are arithmetic and live in `Blanc/CL/Principal.lean` and `FeeGrowth.lean`.
-/

namespace Blanc.CL.Model


open TickMath SqrtPriceMath PositionKey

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
theorem Refines.inside {st : Store K} {s : Pool K} (R : Refines st s) (i : Fin 2) {lo hi : Int}
    (hlo : InI 24 lo) (hhi : InI 24 hi) :
    getFeeGrowthInside st.view.tick lo hi (st.view.feeGrowthGlobal i)
        ((st.view.ticks lo).outside i) ((st.view.ticks hi).outside i)
      = wrapU 256 (s.insideU i lo hi) := by
  rw [R.tick]
  exact getFeeGrowthInside_wrap s.tick lo hi (R.global i) (R.outside lo hlo i)
    (R.outside hi hhi i)

/-- The two ends of a valid range are `int24` ticks. -/
theorem checkTicks_inI {lo hi : Int} (h : checkTicks lo hi) : InI 24 lo ∧ InI 24 hi := by
  unfold checkTicks at h
  unfold InI
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num only <;> omega

/-- **A live position's claim is at most its term of the potential.** -/
theorem claim_le_value {st : Store K} {s : Pool K} (wf : WellFormed s) (R : Refines st s)
    {k : K} (hk : k ∈ s.live) (i : Fin 2) : (st.claim i k : ℚ) ≤ s.value i k := by
  unfold Store.claim Pool.value
  dsimp only
  have hw := checkTicks_inI (wf.range k hk)
  rw [R.inside i hw.1 hw.2, R.sqrtPrice, R.tick, R.posLiquidity]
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
