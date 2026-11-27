import Blanc.CL.Model.Stretch


/-!
# A swap's tick crossing

Crossing tick `t` (`Pool.crossTick` on the ghosts) sets each side's outside growth at `t` to the
global growth less the old outside growth, and moves the stored tick across `t`: from `t` to
`t − 1` leftward, from `t − 1` to `t` rightward. The price does not move (it is `P(t)`).

* `cross_insideU`: every valid range's growth inside is unchanged (the three-case identity);
* `cross_potential`: hence the potential is unchanged on both sides (the exact principal is a
  function of the price);
* `cross_active`: the positions in range afterwards carry the active liquidity less `t`'s net
  liquidity leftward, plus it rightward (`WellFormed.net`).
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-- The tick record after crossing: outside growths flipped against the global growths. -/
def Pool.flipped (s : Pool K) (t : Int) : Tick :=
  { s.ticks t with out0 := s.global0 - (s.ticks t).out0, out1 := s.global1 - (s.ticks t).out1 }

/-- The pool after crossing `t`: stored tick `t'`, active liquidity `L'`, `t`'s record flipped. -/
def Pool.cross (s : Pool K) (t t' : Int) (L' : Nat) : Pool K :=
  { s with tick := t', liquidity := L', ticks := Function.update s.ticks t (s.flipped t) }

/-- The direction of a crossing: leftward from `t` to `t − 1`, rightward from `t − 1` to `t`. -/
def Crosses (tick t t' : Int) : Prop := (tick = t ∧ t' = t - 1) ∨ (tick = t - 1 ∧ t' = t)

theorem flipped_out (s : Pool K) (t : Int) (i : Fin 2) :
    (s.flipped t).out i = s.global i - (s.ticks t).out i := by
  unfold Pool.flipped Tick.out Pool.global
  split <;> rfl

/-- **Crossing keeps every valid range's growth inside.** -/
theorem cross_insideU {s : Pool K} {t t' : Int} {L' : Nat} (hc : Crosses s.tick t t')
    {lo hi : Int} (hlh : lo < hi) (i : Fin 2) :
    (s.cross t t' L').insideU i lo hi = s.insideU i lo hi := by
  have hg : (s.cross t t' L').global i = s.global i := rfl
  unfold Pool.insideU
  rw [hg]
  have htk : (s.cross t t' L').tick = t' := rfl
  have hticks : (s.cross t t' L').ticks = Function.update s.ticks t (s.flipped t) := rfl
  rw [htk, hticks]
  unfold feeGrowthInsideU
  by_cases hl : lo = t
  · subst hl
    rw [Function.update_self, Function.update_of_ne (Ne.symm (Int.ne_of_lt hlh)), flipped_out]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; split_ifs <;> first | omega | ring
    · rw [h1, h2]; split_ifs <;> first | omega | ring
  by_cases hh : hi = t
  · subst hh
    rw [Function.update_self, Function.update_of_ne hl, flipped_out]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; split_ifs <;> first | omega | ring
    · rw [h1, h2]; split_ifs <;> first | omega | ring
  rw [Function.update_of_ne hl, Function.update_of_ne hh]
  have e1 : (t' < lo ↔ s.tick < lo) := by rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have e2 : (hi ≤ t' ↔ hi ≤ s.tick) := by rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  by_cases a : s.tick < lo
  · rw [if_pos (e1.mpr a), if_pos a]
  · rw [if_neg (fun h => a (e1.mp h)), if_neg a]
    by_cases b : hi ≤ s.tick
    · rw [if_pos (e2.mpr b), if_pos b]
    · rw [if_neg (fun h => b (e2.mp h)), if_neg b]

/-- **Crossing keeps the potential.** -/
theorem cross_potential {s : Pool K} (wf : WellFormed s) {t t' : Int} {L' : Nat}
    (hc : Crosses s.tick t t') (i : Fin 2) : (s.cross t t' L').potential i = s.potential i := by
  unfold Pool.potential
  apply Finset.sum_congr rfl
  intro k hk
  unfold Pool.value
  rw [cross_insideU hc (wf.range k hk).1 i]
  rfl

/-- **The active liquidity after crossing**: the in-range sum at the new tick is the active
liquidity less the crossed tick's net liquidity leftward, plus it rightward. -/
theorem cross_active {s : Pool K} (wf : WellFormed s) {t t' : Int} (hc : Crosses s.tick t t') :
    s.liqSum (fun k => lower k ≤ t' ∧ t' < upper k)
      = s.liquidity + (if t' = t - 1 then -(s.ticks t).net else (s.ticks t).net) := by
  rw [wf.active, wf.net t]
  unfold Pool.liqSum
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter]
  have hr : ∀ k ∈ s.live, lower k < upper k := fun k hk => (wf.range k hk).1
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [if_pos h2, h1, h2, neg_sub, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have := hr k hk
    split_ifs <;> omega
  · rw [if_neg (by omega), h1, h2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have := hr k hk
    split_ifs <;> omega

end Blanc.CL.Model
