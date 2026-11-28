import Blanc.CL.Model.ModifyLiquidityLaw
import Blanc.CL.Model.SwapWF
import Blanc.CL.TickMathMono
import Blanc.CL.TickMathBracket

/-!
# A swap step stays inside a stretch

When no tick strictly between the stored tick and a bound has gross liquidity, no live
position's boundary lies there (a boundary carries the position's liquidity, `gross_ge_one`),
so a price move toward that bound, with the stored tick moving inside it, is a `Stretch`:

* `stretch_left`: no gross liquidity in `(B, τ]`, the new tick in `[B, τ]`, the new price in
  `[P(B), p]`;
* `stretch_right`: no gross liquidity in `(τ, C]`, the new tick in `[τ, C]`, the new price in
  `[p, P(C + 1)]`.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

theorem live_gross {s : Pool K} (wf : WellFormed s) {k : K} (hk : k ∈ s.live) :
    0 < (s.ticks (lower k)).gross ∧ 0 < (s.ticks (upper k)).gross := by
  have hL := (wf.live k).mp hk
  have a := gross_ge_one wf hk (Or.inl rfl)
  have b := gross_ge_one wf hk (Or.inr rfl)
  omega

theorem stretch_left {s : Pool K} (wf : WellFormed s) {B t' : Int} {p' : Nat}
    (hB1 : -887272 ≤ B) (hBt : B ≤ t') (ht' : t' ≤ s.tick)
    (hnone : ∀ t, B < t → t ≤ s.tick → (s.ticks t).gross = 0)
    (hpB : sqrtPriceAtTick B ≤ p') (hp' : p' ≤ s.sqrtPrice) : Stretch s p' t' := by
  have hτ := wf.tickRange
  have htp := wf.tickPrice
  have hb : ∀ k ∈ s.live, ¬ (B < lower k ∧ lower k ≤ s.tick) ∧ ¬ (B < upper k ∧ upper k ≤ s.tick) :=
    fun k hk => by
      obtain ⟨g1, g2⟩ := live_gross wf hk
      exact ⟨fun h => by rw [hnone _ h.1 h.2] at g1; omega,
        fun h => by rw [hnone _ h.1 h.2] at g2; omega⟩
  have hmin : min s.sqrtPrice p' = p' := Nat.min_eq_right hp'
  have hmax : max s.sqrtPrice p' = s.sqrtPrice := Nat.max_eq_left hp'
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk hr => ?_, fun k hk hr => ?_⟩
  · have := hb k hk; omega
  · have := hb k hk; omega
  · have h1 := hb k hk
    have hc := wf.range k hk
    unfold Pool.inRange at hr
    unfold checkTicks at hc
    rw [hmin, hmax]
    refine ⟨le_trans (sqrtPriceAtTick_le hc.2.1 (by omega) (by omega)) hpB,
      le_trans htp.2 (sqrtPriceAtTick_le (by omega) (by omega) hc.2.2)⟩
  · have h1 := hb k hk
    have hc := wf.range k hk
    unfold Pool.inRange at hr
    unfold checkTicks at hc
    rw [hmin, hmax]
    by_cases hlo : s.tick < lower k
    · exact Or.inl (le_trans htp.2 (sqrtPriceAtTick_le (by omega) (by omega) (by omega)))
    · exact Or.inr (le_trans (sqrtPriceAtTick_le (by omega) (by omega) (by omega)) hpB)

theorem stretch_right {s : Pool K} (wf : WellFormed s) {C t' : Int} {p' : Nat}
    (hC : C < 887272) (ht' : s.tick ≤ t') (htC : t' ≤ C)
    (hnone : ∀ t, s.tick < t → t ≤ C → (s.ticks t).gross = 0)
    (hp : s.sqrtPrice ≤ p') (hpC : p' ≤ sqrtPriceAtTick (C + 1)) : Stretch s p' t' := by
  have hτ := wf.tickRange
  have htp := wf.tickPrice
  have hb : ∀ k ∈ s.live, ¬ (s.tick < lower k ∧ lower k ≤ C) ∧ ¬ (s.tick < upper k ∧ upper k ≤ C) :=
    fun k hk => by
      obtain ⟨g1, g2⟩ := live_gross wf hk
      exact ⟨fun h => by rw [hnone _ h.1 h.2] at g1; omega,
        fun h => by rw [hnone _ h.1 h.2] at g2; omega⟩
  have hmin : min s.sqrtPrice p' = s.sqrtPrice := Nat.min_eq_left hp
  have hmax : max s.sqrtPrice p' = p' := Nat.max_eq_right hp
  refine ⟨fun k hk => ?_, fun k hk => ?_, fun k hk hr => ?_, fun k hk hr => ?_⟩
  · have := hb k hk; omega
  · have := hb k hk; omega
  · have h1 := hb k hk
    have hc := wf.range k hk
    unfold Pool.inRange at hr
    unfold checkTicks at hc
    rw [hmin, hmax]
    refine ⟨le_trans (sqrtPriceAtTick_le hc.2.1 (by omega) (by omega)) htp.1,
      le_trans hpC (sqrtPriceAtTick_le (by omega) (by omega) hc.2.2)⟩
  · have h1 := hb k hk
    have hc := wf.range k hk
    unfold Pool.inRange at hr
    unfold checkTicks at hc
    rw [hmin, hmax]
    by_cases hlo : s.tick < lower k
    · exact Or.inl (le_trans hpC (sqrtPriceAtTick_le (by omega) (by omega) (by omega)))
    · exact Or.inr (le_trans (sqrtPriceAtTick_le (by omega) (by omega) (by omega)) htp.1)

end Blanc.CL.Model
