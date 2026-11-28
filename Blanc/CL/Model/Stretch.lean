import Blanc.CL.Model.Laws
import Mathlib.Tactic.FieldSimp


/-!
# A swap's stretch: the potential when the price moves with no position boundary crossed

Over a stretch of constant active liquidity the price moves from `p` to `p'`, the stored tick
moves without passing any live position's boundary, and the input side's global growth rises by
the growth the step credits. Then (`stretch_potential`) on each side the potential changes by
the active liquidity times the exact principal per unit of liquidity (`unitDelta`), plus, on a
side whose growth rose by `g`, `g · active / 2^128`. A position in range has its exact principal
moved by that per-unit amount (`principalAt_stretch`); a position out of range keeps it
(`principalAt_frozen`, the clamp); the in-range liquidity sums to the active liquidity
(`WellFormed.active`).
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-- The exact principal on side `i` per unit of liquidity gained when the price moves from `p`
to `p'` inside a range: `2^96·(1/p' − 1/p)` of token 0, `(p' − p)/2^96` of token 1. -/
def unitDelta (i : Fin 2) (p p' : Nat) : ℚ :=
  if i = 0 then 2 ^ 96 * (1 / (p' : ℚ) - 1 / (p : ℚ)) else ((p' : ℚ) - p) / 2 ^ 96

private theorem amount0Exact_eq {L a b : Nat} (ha : 0 < a) (hab : a ≤ b) :
    amount0Exact L a b = (L : ℚ) * 2 ^ 96 * (1 / (a : ℚ) - 1 / (b : ℚ)) := by
  unfold amount0Exact
  rw [Nat.max_eq_right hab, Nat.min_eq_left hab, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
    Nat.cast_sub hab, Nat.cast_pow]
  have : (0 : ℚ) < a := by exact_mod_cast ha
  have : (0 : ℚ) < b := by exact_mod_cast (lt_of_lt_of_le ha hab)
  field_simp
  push_cast
  ring

private theorem amount1Exact_eq {L a b : Nat} (hab : a ≤ b) :
    amount1Exact L a b = (L : ℚ) * ((b : ℚ) - a) / 2 ^ 96 := by
  unfold amount1Exact
  rw [Nat.max_eq_right hab, Nat.min_eq_left hab, Nat.cast_mul, Nat.cast_sub hab]

/-- **A position in range across the stretch** has its exact principal moved by its liquidity
times `unitDelta`. -/
theorem principalAt_stretch (i : Fin 2) (L : Nat) {lo hi : Int} {p p' : Nat} (hp : 0 < p)
    (hp' : 0 < p') (h1 : sqrtPriceAtTick lo ≤ min p p') (h2 : max p p' ≤ sqrtPriceAtTick hi) :
    principalAt i L lo hi p' = principalAt i L lo hi p + L * unitDelta i p p' := by
  have a1 : sqrtPriceAtTick lo ≤ p := h1.trans (Nat.min_le_left _ _)
  have a2 : sqrtPriceAtTick lo ≤ p' := h1.trans (Nat.min_le_right _ _)
  have b1 : p ≤ sqrtPriceAtTick hi := (Nat.le_max_left _ _).trans h2
  have b2 : p' ≤ sqrtPriceAtTick hi := (Nat.le_max_right _ _).trans h2
  unfold principalAt unitDelta
  dsimp only
  rw [Nat.max_eq_left a1, Nat.min_eq_left b1, Nat.max_eq_left a2, Nat.min_eq_left b2]
  by_cases hi0 : i = 0
  · rw [if_pos hi0, if_pos hi0, if_pos hi0, amount0Exact_eq hp b1, amount0Exact_eq hp' b2]
    ring
  · rw [if_neg hi0, if_neg hi0, if_neg hi0, amount1Exact_eq a1, amount1Exact_eq a2]
    ring

/-- **A position out of range across the stretch** keeps its exact principal (the clamp). -/
theorem principalAt_frozen (i : Fin 2) (L : Nat) {lo hi : Int} {p p' : Nat}
    (h : max p p' ≤ sqrtPriceAtTick lo ∨ sqrtPriceAtTick hi ≤ min p p') :
    principalAt i L lo hi p' = principalAt i L lo hi p := by
  unfold principalAt
  dsimp only
  have e : min (max p' (sqrtPriceAtTick lo)) (sqrtPriceAtTick hi)
      = min (max p (sqrtPriceAtTick lo)) (sqrtPriceAtTick hi) := by
    rcases h with h | h
    · have a1 : p ≤ sqrtPriceAtTick lo := (Nat.le_max_left _ _).trans h
      have a2 : p' ≤ sqrtPriceAtTick lo := (Nat.le_max_right _ _).trans h
      rw [Nat.max_eq_right a1, Nat.max_eq_right a2]
    · have a1 : sqrtPriceAtTick hi ≤ p := h.trans (Nat.min_le_left _ _)
      have a2 : sqrtPriceAtTick hi ≤ p' := h.trans (Nat.min_le_right _ _)
      rw [Nat.min_eq_right (a1.trans (Nat.le_max_left _ _)),
        Nat.min_eq_right (a2.trans (Nat.le_max_left _ _))]
  rw [e]

/-- The sum over the live positions in range of `L · c` is the active liquidity times `c`. -/
theorem sum_inRange_mul {s : Pool K} (wf : WellFormed s) (c : ℚ) :
    ∑ k ∈ s.live, (if s.inRange k then ((s.pos k).liquidity : ℚ) * c else 0)
      = (s.liquidity : ℚ) * c := by
  have h := sum_inRange wf (c * 2 ^ 128)
  have e : ∀ k ∈ s.live, (if s.inRange k then ((s.pos k).liquidity : ℚ) * c else 0)
      = (if s.inRange k then c * 2 ^ 128 * ((s.pos k).liquidity : ℚ) / 2 ^ 128 else 0) := by
    intro k _
    split
    · field_simp
    · rfl
  rw [Finset.sum_congr rfl e, h]
  field_simp

/-- What a stretch keeps: for each live position, the stored tick stays on the same side of
both of its ends, and the price interval lies inside its range when it is in range, and on one
side of it otherwise. -/
structure Stretch (s : Pool K) (p' : Nat) (t' : Int) : Prop where
  lowerSide : ∀ k ∈ s.live, (s.tick < lower k ↔ t' < lower k)
  upperSide : ∀ k ∈ s.live, (upper k ≤ s.tick ↔ upper k ≤ t')
  inside : ∀ k ∈ s.live, s.inRange k →
    sqrtPriceAtTick (lower k) ≤ min s.sqrtPrice p' ∧ max s.sqrtPrice p' ≤ sqrtPriceAtTick (upper k)
  outside : ∀ k ∈ s.live, ¬ s.inRange k →
    max s.sqrtPrice p' ≤ sqrtPriceAtTick (lower k) ∨ sqrtPriceAtTick (upper k) ≤ min s.sqrtPrice p'

/-- The pool after a stretch: price `p'`, stored tick `t'`, global growths raised by `g0, g1`. -/
def Pool.afterStretch (s : Pool K) (p' : Nat) (t' : Int) (g0 g1 : Int) : Pool K :=
  { s with sqrtPrice := p', tick := t', global0 := s.global0 + g0, global1 := s.global1 + g1 }

/-- The growth added on side `i`. -/
def pick (i : Fin 2) (g0 g1 : Int) : Int := if i = 0 then g0 else g1

theorem afterStretch_insideU {s : Pool K} {p' : Nat} {t' g0 g1 : Int} (hS : Stretch s p' t')
    {k : K} (hk : k ∈ s.live) (i : Fin 2) :
    (s.afterStretch p' t' g0 g1).insideU i (lower k) (upper k)
      = s.insideU i (lower k) (upper k) + (if s.inRange k then pick i g0 g1 else 0) := by
  have e1 := hS.lowerSide k hk
  have e2 := hS.upperSide k hk
  unfold Pool.insideU Pool.afterStretch feeGrowthInsideU Pool.global Pool.inRange pick
  dsimp only
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    split_ifs <;> omega
  · simp only [hi, ite_false]
    split_ifs <;> omega

/-- **The potential after a stretch.** -/
theorem stretch_potential {s : Pool K} (wf : WellFormed s) {p' : Nat} {t' g0 g1 : Int}
    (hp' : 0 < p') (hS : Stretch s p' t') (i : Fin 2) :
    (s.afterStretch p' t' g0 g1).potential i
      = s.potential i + (s.liquidity : ℚ) * unitDelta i s.sqrtPrice p'
        + (pick i g0 g1 : ℚ) * s.liquidity / 2 ^ 128 := by
  have hp : 0 < s.sqrtPrice := by
    have := wf.price.1; unfold minSqrtPrice at this; omega
  have hv : ∀ k ∈ s.live, (s.afterStretch p' t' g0 g1).value i k
      = s.value i k + (if s.inRange k then ((s.pos k).liquidity : ℚ) * unitDelta i s.sqrtPrice p'
          else 0)
        + (if s.inRange k then (pick i g0 g1 : ℚ) * ((s.pos k).liquidity : ℚ) / 2 ^ 128
          else 0) := by
    intro k hk
    unfold Pool.value
    rw [afterStretch_insideU hS hk i]
    have hprin : principalAt i (s.pos k).liquidity (lower k) (upper k) p'
        = principalAt i (s.pos k).liquidity (lower k) (upper k) s.sqrtPrice
          + (if s.inRange k then ((s.pos k).liquidity : ℚ) * unitDelta i s.sqrtPrice p' else 0) := by
      by_cases hr : s.inRange k
      · rw [if_pos hr]
        obtain ⟨h1, h2⟩ := hS.inside k hk hr
        exact principalAt_stretch i _ hp hp' h1 h2
      · rw [if_neg hr, add_zero]
        exact principalAt_frozen i _ (hS.outside k hk hr)
    have hsame : (s.afterStretch p' t' g0 g1).pos = s.pos := rfl
    have hsp : (s.afterStretch p' t' g0 g1).sqrtPrice = p' := rfl
    rw [hsame, hsp, hprin]
    by_cases hr : s.inRange k
    · simp only [hr, if_true, feesExact_add]
      ring
    · simp only [hr, if_false, add_zero]
  unfold Pool.potential
  have hlive : (s.afterStretch p' t' g0 g1).live = s.live := rfl
  rw [hlive, Finset.sum_congr rfl hv, Finset.sum_add_distrib, Finset.sum_add_distrib,
    sum_inRange_mul wf, sum_inRange wf]

end Blanc.CL.Model
