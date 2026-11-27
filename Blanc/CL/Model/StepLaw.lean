import Blanc.CL.Model.Crossing
import Blanc.CL.Model.FeeLaws


/-!
# Fact (i) for one swap step over a stretch

A swap step (`SwapMath.computeSwapStep` at the active liquidity) that stays inside a stretch
(`Stretch`) moves the potential, on the input side, by at most what the step charges less the
protocol's part, and, on the output side, by at most minus what it pays out:

* input side: `Φ' + protocolPart ≤ Φ + amountIn + feeAmount`: the exact principal the positions
  gain is at most `amountIn` (the step's price law), and the fees they gain,
  `growth · active / 2^128`, are at most the positions' part of the fee (the credit rounds down),
  which with the protocol's part is the fee;
* output side: `Φ' ≤ Φ − amountOut`: the step pays out at most the exact principal the
  positions lose.

`step_law_left` (price falls, token 0 in) and `step_law_right` (price rises, token 1 in). The
pool after the step is `afterStretch` with the input side's growth raised by the step's credit,
exactly as `swapStep` computes it.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath SwapMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

private theorem unit0_le {L p p' A : Nat} (hp' : 0 < p') (hle : p' ≤ p)
    (h : L * 2 ^ 96 * (p - p') ≤ A * (p * p')) : (L : ℚ) * unitDelta 0 p p' ≤ A := by
  unfold unitDelta
  rw [if_pos rfl]
  have hp : (0 : ℚ) < p := by exact_mod_cast (lt_of_lt_of_le hp' hle)
  have hp'q : (0 : ℚ) < p' := by exact_mod_cast hp'
  have hq : (L : ℚ) * 2 ^ 96 * ((p : ℚ) - p') ≤ (A : ℚ) * (p * p') := by
    have := (Nat.cast_le (α := ℚ)).mpr h
    push_cast [Nat.cast_sub hle] at this
    exact this
  have e : (L : ℚ) * (2 ^ 96 * (1 / (p' : ℚ) - 1 / (p : ℚ)))
      = (L : ℚ) * 2 ^ 96 * ((p : ℚ) - p') / (p * p') := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  exact hq

private theorem unit1_neg {L p p' B : Nat} (hle : p' ≤ p) (h : B * 2 ^ 96 ≤ L * (p - p')) :
    (L : ℚ) * unitDelta 1 p p' ≤ -(B : ℚ) := by
  unfold unitDelta
  rw [if_neg (by decide)]
  have hq : (B : ℚ) * 2 ^ 96 ≤ (L : ℚ) * ((p : ℚ) - p') := by
    have := (Nat.cast_le (α := ℚ)).mpr h
    push_cast [Nat.cast_sub hle] at this
    exact this
  have e : (L : ℚ) * (((p' : ℚ) - p) / 2 ^ 96) = -((L : ℚ) * ((p : ℚ) - p') / 2 ^ 96) := by ring
  rw [e, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  exact hq

private theorem unit1_le {L p p' A : Nat} (hle : p ≤ p') (h : L * (p' - p) ≤ A * 2 ^ 96) :
    (L : ℚ) * unitDelta 1 p p' ≤ A := by
  unfold unitDelta
  rw [if_neg (by decide)]
  have hq : (L : ℚ) * ((p' : ℚ) - p) ≤ (A : ℚ) * 2 ^ 96 := by
    have := (Nat.cast_le (α := ℚ)).mpr h
    push_cast [Nat.cast_sub hle] at this
    exact this
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  exact hq

private theorem unit0_neg {L p p' B : Nat} (hp : 0 < p) (hle : p ≤ p')
    (h : B * (p' * p) ≤ L * 2 ^ 96 * (p' - p)) : (L : ℚ) * unitDelta 0 p p' ≤ -(B : ℚ) := by
  unfold unitDelta
  rw [if_pos rfl]
  have hpq : (0 : ℚ) < p := by exact_mod_cast hp
  have hp'q : (0 : ℚ) < p' := by exact_mod_cast (lt_of_lt_of_le hp hle)
  have hq : (B : ℚ) * (p' * p) ≤ (L : ℚ) * 2 ^ 96 * ((p' : ℚ) - p) := by
    have := (Nat.cast_le (α := ℚ)).mpr h
    push_cast [Nat.cast_sub hle] at this
    exact this
  have e : (L : ℚ) * (2 ^ 96 * (1 / (p' : ℚ) - 1 / (p : ℚ)))
      = -((L : ℚ) * 2 ^ 96 * ((p' : ℚ) - p) / (p' * p)) := by
    field_simp
    ring
  rw [e, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  exact hq

/-- The growth a step credits, as `swapStep` computes it. -/
def stepGrowth (lp L : Nat) : Nat := if 0 < L then growthCredit lp L else 0

private theorem growth_le {lp L : Nat} (hlp : lp < 2 ^ 128) :
    ((stepGrowth lp L : Nat) : ℚ) * L / 2 ^ 128 ≤ lp := by
  unfold stepGrowth
  split
  · rename_i hL
    have := growthCredit_mul_le (Nat.pos_iff_ne_zero.mp hL) hlp
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast this
  · rw [Nat.cast_zero, zero_mul, zero_div]; exact Nat.cast_nonneg _

/-- The fee split of a step: the positions' part is below `2^128` and, with the protocol's part,
is the fee. -/
private theorem split_facts {pf sf : Nat} {r : StepResult} (hpf : pf ≤ sf) (hpf1 : pf ≤ 1000)
    (hsf : sf ≤ maxSwapFee) (hig : r.amountIn + r.feeAmount ≤ 2 ^ 127)
    (hrate : (r.amountIn + r.feeAmount) * sf ≤ r.feeAmount * maxSwapFee) :
    subW r.feeAmount (protocolPart pf sf r.amountIn r.feeAmount) < 2 ^ 128 ∧
    subW r.feeAmount (protocolPart pf sf r.amountIn r.feeAmount)
      + protocolPart pf sf r.amountIn r.feeAmount = r.feeAmount := by
  have hle : protocolPart pf sf r.amountIn r.feeAmount ≤ r.feeAmount :=
    protocolPart_le hpf (by unfold maxSwapFee at hrate; exact hrate)
      (by calc (r.amountIn + r.feeAmount) * pf ≤ (r.amountIn + r.feeAmount) * 1000 :=
                Nat.mul_le_mul_left _ hpf1
              _ < 2 ^ 256 := by omega) (by omega)
  have hadd := lpPart_add hle (by omega)
  unfold lpPart at hadd
  exact ⟨by omega, hadd⟩

/-- **One step, price falling (token 0 in, token 1 out), over a stretch.** -/
theorem step_law_left {s : Pool K} (wf : WellFormed s) {target : Nat} {a : Int} {pf sf : Nat}
    {r : StepResult} {t' : Int}
    (ht : 0 < target) (htp : target ≤ s.sqrtPrice)
    (hst : computeSwapStep s.sqrtPrice target s.liquidity a sf = some r)
    (hpf : pf ≤ sf) (hpf1 : pf ≤ 1000) (hsf : sf ≤ maxSwapFee)
    (hig : r.amountIn + r.feeAmount ≤ 2 ^ 127) (hS : Stretch s r.sqrtPriceNext t') :
    let g := stepGrowth (subW r.feeAmount (protocolPart pf sf r.amountIn r.feeAmount)) s.liquidity
    let s' := s.afterStretch r.sqrtPriceNext t' g 0
    s'.potential 0 + protocolPart pf sf r.amountIn r.feeAmount
        ≤ s.potential 0 + (r.amountIn + r.feeAmount) ∧
      s'.potential 1 ≤ s.potential 1 - r.amountOut := by
  intro g s'
  have hp160 : s.sqrtPrice < 2 ^ 160 := by
    have := wf.price.2; unfold maxSwapFee maxSqrtPrice at *; omega
  obtain ⟨h1, h2, h3, h4⟩ := computeSwapStep_laws_left hp160 ht htp wf.activeLt hst
  have hp' : 0 < r.sqrtPriceNext := lt_of_lt_of_le ht h1
  obtain ⟨hlp, hadd⟩ := split_facts hpf hpf1 hsf hig (computeSwapStep_fee hsf hst)
  have e0 := stretch_potential (g0 := (g : Int)) (g1 := 0) wf hp' hS 0
  have e1 := stretch_potential (g0 := (g : Int)) (g1 := 0) wf hp' hS 1
  unfold pick at e0 e1
  rw [if_pos rfl] at e0
  rw [if_neg (by decide), Int.cast_zero, zero_mul, zero_div, add_zero] at e1
  have u0 := unit0_le hp' h2 h3
  have u1 := unit1_neg h2 h4
  have gq := growth_le (L := s.liquidity) hlp
  have hadd' : ((subW r.feeAmount (protocolPart pf sf r.amountIn r.feeAmount) : Nat) : ℚ)
      + (protocolPart pf sf r.amountIn r.feeAmount : ℚ) = r.feeAmount := by exact_mod_cast hadd
  constructor
  · rw [e0]
    push_cast at gq ⊢
    linarith
  · rw [e1]
    linarith

/-- **One step, price rising (token 1 in, token 0 out), over a stretch.** -/
theorem step_law_right {s : Pool K} (wf : WellFormed s) {target : Nat} {a : Int} {pf sf : Nat}
    {r : StepResult} {t' : Int}
    (hpt : s.sqrtPrice < target) (ht160 : target < 2 ^ 160)
    (hst : computeSwapStep s.sqrtPrice target s.liquidity a sf = some r)
    (hpf : pf ≤ sf) (hpf1 : pf ≤ 1000) (hsf : sf ≤ maxSwapFee)
    (hig : r.amountIn + r.feeAmount ≤ 2 ^ 127) (hS : Stretch s r.sqrtPriceNext t') :
    let g := stepGrowth (subW r.feeAmount (protocolPart pf sf r.amountIn r.feeAmount)) s.liquidity
    let s' := s.afterStretch r.sqrtPriceNext t' 0 g
    s'.potential 1 + protocolPart pf sf r.amountIn r.feeAmount
        ≤ s.potential 1 + (r.amountIn + r.feeAmount) ∧
      s'.potential 0 ≤ s.potential 0 - r.amountOut := by
  intro g s'
  have hp0 : 0 < s.sqrtPrice := by
    have := wf.price.1; unfold minSqrtPrice at this; omega
  obtain ⟨h1, h2, h3, h4⟩ := computeSwapStep_laws_right hp0 hpt ht160 wf.activeLt hst
  have hp' : 0 < r.sqrtPriceNext := lt_of_lt_of_le hp0 h1
  obtain ⟨hlp, hadd⟩ := split_facts hpf hpf1 hsf hig (computeSwapStep_fee hsf hst)
  have e0 := stretch_potential (g0 := 0) (g1 := (g : Int)) wf hp' hS 0
  have e1 := stretch_potential (g0 := 0) (g1 := (g : Int)) wf hp' hS 1
  unfold pick at e0 e1
  rw [if_neg (by decide)] at e1
  rw [if_pos rfl, Int.cast_zero, zero_mul, zero_div, add_zero] at e0
  have u1 := unit1_le h1 h3
  have u0 := unit0_neg hp0 h1 h4
  have gq := growth_le (L := s.liquidity) hlp
  have hadd' : ((subW r.feeAmount (protocolPart pf sf r.amountIn r.feeAmount) : Nat) : ℚ)
      + (protocolPart pf sf r.amountIn r.feeAmount : ℚ) = r.feeAmount := by exact_mod_cast hadd
  constructor
  · rw [e1]
    push_cast at gq ⊢
    linarith
  · rw [e0]
    linarith

theorem unitDelta_self (i : Fin 2) (p : Nat) : unitDelta i p p = 0 := by
  unfold unitDelta
  split <;> ring

/-- **One step, price rising, target possibly at the price.** A rightward step whose target is
the price itself (the price sits on the next tick's price, after a leftward crossing that ended
there) moves nothing and pays out nothing; otherwise `step_law_right`. -/
theorem step_law_right_le {s : Pool K} (wf : WellFormed s) {target : Nat} {a : Int} {pf sf : Nat}
    {r : StepResult} {t' : Int}
    (hpt : s.sqrtPrice ≤ target) (ht160 : target < 2 ^ 160)
    (hst : computeSwapStep s.sqrtPrice target s.liquidity a sf = some r)
    (hpf : pf ≤ sf) (hpf1 : pf ≤ 1000) (hsf : sf ≤ maxSwapFee)
    (hig : r.amountIn + r.feeAmount ≤ 2 ^ 127) (hS : Stretch s r.sqrtPriceNext t') :
    let g := stepGrowth (subW r.feeAmount (protocolPart pf sf r.amountIn r.feeAmount)) s.liquidity
    let s' := s.afterStretch r.sqrtPriceNext t' 0 g
    s'.potential 1 + protocolPart pf sf r.amountIn r.feeAmount
        ≤ s.potential 1 + (r.amountIn + r.feeAmount) ∧
      s'.potential 0 ≤ s.potential 0 - r.amountOut := by
  rcases Nat.lt_or_eq_of_le hpt with hlt | heq
  · exact step_law_right wf hlt ht160 hst hpf hpf1 hsf hig hS
  intro g s'
  have hp0 : 0 < s.sqrtPrice := by
    have := wf.price.1; unfold minSqrtPrice at this; omega
  have hp160 : s.sqrtPrice < 2 ^ 160 := by rw [heq]; exact ht160
  rw [← heq] at hst
  obtain ⟨h1, h2, -, h4⟩ := computeSwapStep_laws_left hp160 hp0 (le_refl _) wf.activeLt hst
  have hpe : r.sqrtPriceNext = s.sqrtPrice := le_antisymm h2 h1
  have hout : r.amountOut = 0 := by rw [hpe, Nat.sub_self, Nat.mul_zero] at h4; omega
  obtain ⟨hlp, hadd⟩ := split_facts hpf hpf1 hsf hig (computeSwapStep_fee hsf hst)
  have hp' : 0 < r.sqrtPriceNext := by omega
  have e0 := stretch_potential (g0 := 0) (g1 := (g : Int)) wf hp' hS 0
  have e1 := stretch_potential (g0 := 0) (g1 := (g : Int)) wf hp' hS 1
  unfold pick at e0 e1
  rw [if_neg (by decide)] at e1
  rw [if_pos rfl, Int.cast_zero, zero_mul, zero_div, add_zero] at e0
  have u0 : ∀ i, unitDelta i s.sqrtPrice r.sqrtPriceNext = 0 := fun i => by
    rw [hpe, unitDelta_self]
  rw [u0, mul_zero, add_zero] at e0 e1
  have gq := growth_le (L := s.liquidity) hlp
  have hadd' : ((subW r.feeAmount (protocolPart pf sf r.amountIn r.feeAmount) : Nat) : ℚ)
      + (protocolPart pf sf r.amountIn r.feeAmount : ℚ) = r.feeAmount := by exact_mod_cast hadd
  constructor
  · rw [e1]
    push_cast at gq ⊢
    have : (0 : ℚ) ≤ r.amountIn := Nat.cast_nonneg _
    linarith
  · rw [e0, hout, Nat.cast_zero, sub_zero]

end Blanc.CL.Model
