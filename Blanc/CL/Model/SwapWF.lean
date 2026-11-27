import Blanc.CL.Model.Crossing


/-!
# A swap's stretch and crossing keep the storage facts

`afterStretch_wellFormed`: a stretch to a valid price `p'` and stored tick `t'` that agree, with
nonnegative growth credited, keeps `WellFormed` (the in-range set does not change, so the active
liquidity is still its sum; every growth inside only rises, so every snapshot stays below it).

`cross_wellFormed`: crossing an initialised tick (gross liquidity positive) to a stored tick that
agrees with the unchanged price, with the active liquidity set to the in-range sum at the new
tick (`cross_active`) and below `2^128`, keeps `WellFormed`.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

theorem afterStretch_wellFormed {s : Pool K} (wf : WellFormed s) {p' : Nat} {t' g0 g1 : Int}
    (hS : Stretch s p' t') (hprice : minSqrtPrice ≤ p' ∧ p' < maxSqrtPrice)
    (hrange : -887272 ≤ t' ∧ t' < 887272)
    (htp : sqrtPriceAtTick t' ≤ p' ∧ p' ≤ sqrtPriceAtTick (t' + 1)) (hg0 : 0 ≤ g0) (hg1 : 0 ≤ g1) :
    WellFormed (s.afterStretch p' t' g0 g1) := by
  have hpick : ∀ i, 0 ≤ pick i g0 g1 := fun i => by unfold pick; split <;> omega
  refine ⟨wf.spacing, hprice, hrange, htp, wf.live, wf.range, wf.liquidityLt, wf.activeLt,
    wf.grossLt, ?_, wf.gross, wf.net, wf.cleared, wf.aligned, ?_, ?_⟩
  · have h := wf.active
    unfold Pool.liqSum at h ⊢
    have hlive : (s.afterStretch p' t' g0 g1).live = s.live := rfl
    have hpos : (s.afterStretch p' t' g0 g1).pos = s.pos := rfl
    have hliq : (s.afterStretch p' t' g0 g1).liquidity = s.liquidity := rfl
    have htk : (s.afterStretch p' t' g0 g1).tick = t' := rfl
    rw [hlive, hpos, hliq, htk, h]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext k
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨hk, h1, h2⟩
      have := hS.lowerSide k hk
      have := hS.upperSide k hk
      exact ⟨hk, by omega, by omega⟩
    · rintro ⟨hk, h1, h2⟩
      have := hS.lowerSide k hk
      have := hS.upperSide k hk
      exact ⟨hk, by omega, by omega⟩
  · intro i
    have := wf.globalNonneg i
    have := hpick i
    unfold Pool.global Pool.afterStretch pick at *
    dsimp only
    split <;> rename_i hi <;> simp only [hi, ite_true, ite_false] at * <;> omega
  · intro k hk i
    have h := wf.snapshot k hk i
    have e := afterStretch_insideU (g0 := g0) (g1 := g1) hS hk i
    have := hpick i
    have hpos : (s.afterStretch p' t' g0 g1).pos = s.pos := rfl
    rw [hpos, e]
    split <;> omega

theorem cross_wellFormed {s : Pool K} (wf : WellFormed s) {t t' : Int} {L' : Nat}
    (hc : Crosses s.tick t t') (hgross : 0 < (s.ticks t).gross)
    (hrange : -887272 ≤ t' ∧ t' < 887272)
    (htp : sqrtPriceAtTick t' ≤ s.sqrtPrice ∧ s.sqrtPrice ≤ sqrtPriceAtTick (t' + 1))
    (hL' : (L' : Int) = s.liquidity + (if t' = t - 1 then -(s.ticks t).net else (s.ticks t).net))
    (hLt : L' < 2 ^ 128) :
    WellFormed (s.cross t t' L') := by
  have hticks : ∀ u, ((s.cross t t' L').ticks u).gross = (s.ticks u).gross ∧
      ((s.cross t t' L').ticks u).net = (s.ticks u).net := by
    intro u
    have : (s.cross t t' L').ticks = Function.update s.ticks t (s.flipped t) := rfl
    rw [this]
    by_cases hu : u = t
    · subst hu; rw [Function.update_self]; exact ⟨rfl, rfl⟩
    · rw [Function.update_of_ne hu]; exact ⟨rfl, rfl⟩
  refine ⟨wf.spacing, wf.price, hrange, htp, wf.live, wf.range, wf.liquidityLt, hLt,
    fun u => (hticks u).1 ▸ wf.grossLt u, ?_, fun u => ?_, fun u => ?_, fun u hu => ?_,
    fun u hu => ?_, wf.globalNonneg, fun k hk i => ?_⟩
  · have e := cross_active wf hc
    have h1 : (s.cross t t' L').liqSum (fun k => lower k ≤ (s.cross t t' L').tick ∧
        (s.cross t t' L').tick < upper k) = s.liqSum (fun k => lower k ≤ t' ∧ t' < upper k) := rfl
    rw [h1, e]
    exact hL'
  · rw [(hticks u).1]; exact wf.gross u
  · rw [(hticks u).2]; exact wf.net u
  · rw [(hticks u).1] at hu
    have hne : u ≠ t := fun h => by rw [h] at hu; omega
    have : (s.cross t t' L').ticks u = s.ticks u := Function.update_of_ne hne _ _
    rw [this]
    exact wf.cleared u hu
  · rw [(hticks u).1] at hu
    exact wf.aligned u hu
  · rw [cross_insideU hc (wf.range k hk).1 i]
    exact wf.snapshot k hk i

end Blanc.CL.Model
