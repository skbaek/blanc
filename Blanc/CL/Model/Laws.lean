import Blanc.CL.Model.Ops
import Blanc.CL.Model.FeeLaws
import Blanc.CL.Model.Bridge

/-!
# Fact (i): the delta law, one operation at a time

For each operation of the model, on each side `i`: the potential afterwards plus what the
operation hands the protocol is at most the potential before plus what it charges,
`s'.potential i + c.protocol i ≤ s.potential i + c.amount i`.

* `donate_law`: a donation raises each live in-range position's exact fees by its share of the
  credited growth; the shares sum to `growth · active / 2^128`, at most the amount donated
  (`growthCredit_mul_le`), because active liquidity is the sum over the live positions in range.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]


/-- In range by the stored tick. -/
def Pool.inRange (s : Pool K) (k : K) : Prop := lower k ≤ s.tick ∧ s.tick < upper k

instance (s : Pool K) : DecidablePred s.inRange := fun k => by
  unfold Pool.inRange; infer_instance

/-- `feesExact` is affine in the growth inside. -/
theorem feesExact_add (x d last : Int) (L : Nat) :
    feesExact (x + d) last L = feesExact x last L + (d : ℚ) * L / 2 ^ 128 := by
  unfold feesExact; push_cast; ring

/-- The sum over the live positions in range of `g · L / 2^128` is `g · active / 2^128`. -/
theorem sum_inRange {s : Pool K} (wf : WellFormed s) (g : ℚ) :
    ∑ k ∈ s.live, (if s.inRange k then g * ((s.pos k).liquidity : ℚ) / 2 ^ 128 else 0)
      = g * (s.liquidity : ℚ) / 2 ^ 128 := by
  have hsum : ∑ k ∈ s.live with s.inRange k, ((s.pos k).liquidity : ℚ) = (s.liquidity : ℚ) := by
    have h := wf.active
    unfold Pool.liqSum at h
    have h' : ((s.liquidity : Int) : ℚ) = ((∑ k ∈ s.live with (lower k ≤ s.tick ∧ s.tick < upper k),
        ((s.pos k).liquidity : Int) : Int) : ℚ) := by rw [h]
    rw [Int.cast_natCast, Int.cast_sum] at h'
    rw [h']
    apply Finset.sum_congr rfl
    intro k _
    rw [Int.cast_natCast]
  rw [← Finset.sum_filter]
  have e1 : ∀ k ∈ s.live.filter s.inRange, g * ((s.pos k).liquidity : ℚ) / 2 ^ 128
      = g / 2 ^ 128 * ((s.pos k).liquidity : ℚ) := fun _ _ => by ring
  rw [Finset.sum_congr rfl e1, ← Finset.mul_sum, hsum]
  ring

/-- **The delta law for `donate`.** -/
theorem donate_law {s s' : Pool K} {a0 a1 : Nat} {c : Charge} (wf : WellFormed s)
    (h : donate s a0 a1 = some (s', c)) (i : Fin 2) :
    s'.potential i + c.protocol i ≤ s.potential i + c.amount i := by
  unfold donate at h
  split at h
  · simp only [reduceCtorEq] at h
  rename_i hc
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hL : s.liquidity ≠ 0 := by omega
  -- the growth added on side `i`
  let a : Nat := if i = 0 then a0 else a1
  let g : Nat := if 0 < a then growthCredit a s.liquidity else 0
  have hglob : ∀ x : Pool K, x.global i = (if i = 0 then x.global0 else x.global1) := fun _ => rfl
  have hins : ∀ k, ({ s with
      global0 := if 0 < a0 then s.global0 + growthCredit a0 s.liquidity else s.global0,
      global1 := if 0 < a1 then s.global1 + growthCredit a1 s.liquidity else s.global1 } : Pool K
      ).insideU i (lower k) (upper k)
      = s.insideU i (lower k) (upper k) + (if s.inRange k then (g : Int) else 0) := by
    intro k
    unfold Pool.insideU feeGrowthInsideU Pool.inRange Pool.global
    dsimp only [g, a]
    by_cases hi : i = 0 <;> simp only [hi, ite_true, ite_false] <;>
      split_ifs <;> omega
  unfold Pool.potential Pool.value
  dsimp only
  simp only [hins, feesExact_add, Finset.sum_add_distrib]
  have e : ∀ k ∈ s.live, (((if s.inRange k then (g : Int) else 0 : Int) : ℚ) *
      ((s.pos k).liquidity : ℚ) / 2 ^ 128)
      = if s.inRange k then (g : ℚ) * ((s.pos k).liquidity : ℚ) / 2 ^ 128 else 0 := by
    intro k _
    split_ifs
    · rw [Int.cast_natCast]
    · rw [Int.cast_zero, zero_mul, zero_div]
  rw [Finset.sum_congr rfl e, sum_inRange wf]
  have hamt : (⟨(a0 : Int), (a1 : Int), 0, 0⟩ : Charge).amount i = (a : Int) := by
    unfold Charge.amount; dsimp only [a]; split <;> rfl
  have hprot : (⟨(a0 : Int), (a1 : Int), 0, 0⟩ : Charge).protocol i = 0 := by
    unfold Charge.protocol; split <;> rfl
  rw [hamt, hprot]
  have ha : a < 2 ^ 128 := by dsimp only [a]; split <;> omega
  have hg : g * s.liquidity ≤ a * 2 ^ 128 := by
    dsimp only [g]
    split
    · exact growthCredit_mul_le hL ha
    · rw [Nat.zero_mul]; exact Nat.zero_le _
  have hgq : (g : ℚ) * (s.liquidity : ℚ) / 2 ^ 128 ≤ (a : ℚ) := by
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hg
  push_cast
  linarith

end Blanc.CL.Model
