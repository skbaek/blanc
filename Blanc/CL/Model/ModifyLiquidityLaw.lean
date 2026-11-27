import Blanc.CL.Model.ModifyFrame


/-!
# Fact (i) for `modifyLiquidity`

`modifyLiquidity_law`: for a liquidity change `d` of position `k`, on each side, the potential
afterwards plus what the operation hands the protocol (nothing) is at most the potential before
plus what it charges. The charge is read from what the operation returns: the negation of
`principalSigned` (a removal credited rounded down, an addition charged rounded up) plus the fees
`Position.update` pays (rounded down, counters wrapped).

The proof splits the potential into the changed position's term and the rest. The rest is
unchanged (`modifyLiquidity_frame`). The changed position's term is `own_term_le`: its liquidity
after is `L + d`, its snapshot is reset to the growth inside, which is still the growth inside
afterwards whenever it keeps liquidity (a tick it uses is cleared only when its gross liquidity
falls to zero, and the position's own liquidity is part of that gross liquidity); the fees it is
paid are at most its exact fees before (its ticks have gross liquidity, so they were not
initialised, and the growth inside it is paid on is the one its term counts).
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

theorem ceilDiv_zero_left (n : Nat) : Jaune.ceilDiv 0 n = 0 := by
  unfold Jaune.ceilDiv
  rw [Nat.zero_div, Nat.zero_mod, if_pos rfl]

/-- A zero change is charged and credited nothing. -/
theorem principalSigned_zero (i : Fin 2) (lo hi : Int) (p : Nat) (t : Int) :
    principalSigned i 0 lo hi p t = 0 := by
  unfold principalSigned principalUp amount0Up amount1Up amount0Ceil amount1Ceil
  simp only [Int.lt_irrefl, ite_false, Int.natAbs_zero, Nat.zero_mul, ceilDiv_zero_left]
  split_ifs <;> rfl

/-- A position with no liquidity has a zero term. -/
theorem Pool.value_zero {s : Pool K} {k : K} (i : Fin 2) (h : (s.pos k).liquidity = 0) :
    s.value i k = 0 := by
  unfold Pool.value principalAt amount0Exact amount1Exact feesExact
  dsimp only
  rw [h]
  split <;> simp only [Nat.zero_mul, Nat.cast_zero, zero_div, mul_zero, add_zero]

/-- The potential is the rest plus the term of `k`, when `k` outside the live set has a zero
term. -/
theorem potential_split {s : Pool K} (i : Fin 2) (k : K) (h : k ∉ s.live → s.value i k = 0) :
    s.potential i = ∑ x ∈ s.live.erase k, s.value i x + s.value i k := by
  unfold Pool.potential
  by_cases hk : k ∈ s.live
  · rw [Finset.sum_erase_add _ _ hk]
  · rw [Finset.erase_eq_of_notMem hk, h hk, add_zero]

/-- A position uses ticks carrying at least its liquidity. -/
theorem gross_ge_one {s : Pool K} (wf : WellFormed s) {k : K} {t : Int} (hk : k ∈ s.live)
    (hkt : lower k = t ∨ upper k = t) : ((s.pos k).liquidity : Int) ≤ (s.ticks t).gross := by
  let f : K → Int := fun x =>
    (if lower x = t then ((s.pos x).liquidity : Int) else 0)
      + (if upper x = t then ((s.pos x).liquidity : Int) else 0)
  have hg : ((s.ticks t).gross : Int) = ∑ x ∈ s.live, f x := by
    rw [wf.gross t]
    unfold Pool.liqSum
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    dsimp only [f]; split_ifs <;> omega
  have hfx : ((s.pos k).liquidity : Int) ≤ f k := by
    dsimp only [f]; split_ifs <;> omega
  rw [hg]
  have := Finset.single_le_sum (fun x _ => hf0 x) hk
  omega

/-- **What the ticks update does to the changed position's own ticks.** The fields other than
the ticks are unchanged; when the position had liquidity, its growth inside is unchanged (its
ticks had gross liquidity and were not initialised); when it keeps liquidity, neither of its
ticks is cleared. -/
theorem ticked_own {s s1 : Pool K} (wf : WellFormed s) {k : K} {d : Int} {flL flU : Bool}
    (hlh : lower k ≠ upper k) (hLd : 0 ≤ ((s.pos k).liquidity : Int) + d)
    (hT : (if d ≠ 0 then updateTicks s (lower k) (upper k) d else some (s, false, false))
      = some (s1, flL, flU)) :
    s1.sqrtPrice = s.sqrtPrice ∧ s1.tick = s.tick ∧ s1.global0 = s.global0 ∧
    s1.global1 = s.global1 ∧ s1.pos = s.pos ∧ s1.live = s.live ∧ s1.liquidity = s.liquidity ∧
    (0 < (s.pos k).liquidity → ∀ i, s1.insideU i (lower k) (upper k)
      = s.insideU i (lower k) (upper k)) ∧
    (0 < ((s.pos k).liquidity : Int) + d → ∀ t, (t = lower k ∨ t = upper k) →
      clearedTicks d flL flU (lower k) (upper k) s1.ticks t = s1.ticks t) := by
  by_cases hd0 : d = 0
  · rw [if_neg (not_not.mpr hd0), Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun _ t _ => ?_⟩
    unfold clearedTicks
    rw [if_neg (by omega)]
  rw [if_pos hd0] at hT
  obtain ⟨gL, gU, rfl, hgL, hgU, -, -, -, -, hfL, hfU, -, -⟩ := updateTicks_eq hlh hT
  clear hT
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hL i => ?_, fun hL' t ht => ?_⟩
  · have hk : k ∈ s.live := (wf.live k).mpr hL
    have g1 := gross_ge_one wf hk (Or.inl rfl)
    have g2 := gross_ge_one wf hk (Or.inr rfl)
    have h1 : (s.ticks (lower k)).gross ≠ 0 := by omega
    have h2 : (s.ticks (upper k)).gross ≠ 0 := by omega
    unfold Pool.insideU Pool.global
    dsimp only
    rw [Function.update_of_ne hlh, Function.update_self, Function.update_self]
    unfold updatedTick Tick.out
    simp only [h1, h2, false_and, ite_false]
  · unfold clearedTicks
    by_cases hneg : d < 0
    · have hL : 0 < (s.pos k).liquidity := by omega
      have hk : k ∈ s.live := (wf.live k).mpr hL
      have g1 := gross_ge_one wf hk (Or.inl rfl)
      have g2 := gross_ge_one wf hk (Or.inr rfl)
      have hfL' : flL = false := by
        rw [hfL]
        have a : gL ≠ 0 := by omega
        have b : (s.ticks (lower k)).gross ≠ 0 := by omega
        simp only [a, b, decide_false, bne_self_eq_false]
      have hfU' : flU = false := by
        rw [hfU]
        have a : gU ≠ 0 := by omega
        have b : (s.ticks (upper k)).gross ≠ 0 := by omega
        simp only [a, b, decide_false, bne_self_eq_false]
      rw [hfL', hfU']
      simp only [Bool.false_eq_true, false_and, or_self, and_false, ite_false]
    · rw [if_neg (fun hc => hneg hc.1)]

/-- **`modifyLiquidity` on the changed position.** The new liquidity is `L + d`; price and stored
tick are unchanged; the position is live afterwards exactly when it keeps liquidity; the other
live positions are as before; and on each side the protocol gets nothing, the reset snapshot is
the growth inside afterwards whenever the position keeps liquidity, and the charge is the negated
`principalSigned` plus fees at most the exact fees before. -/
theorem modifyLiquidity_own {s s' : Pool K} {k : K} {d : Int} {c : Charge} (wf : WellFormed s)
    (h : modifyLiquidity s k d = some (s', c)) :
    checkTicks (lower k) (upper k) ∧
    ∃ L' : Nat, (L' : Int) = (s.pos k).liquidity + d ∧ (s'.pos k).liquidity = L' ∧
      s'.sqrtPrice = s.sqrtPrice ∧ (k ∈ s'.live ↔ 0 < L') ∧ s'.live.erase k = s.live.erase k ∧
      ∀ i, c.protocol i = 0 ∧
        (0 < L' → s'.insideU i (lower k) (upper k) = (s'.pos k).last i) ∧
        ∃ fees : Nat, c.amount i = -(principalSigned i d (lower k) (upper k) s.sqrtPrice s.tick
            + fees) ∧
          (fees : ℚ) ≤ feesExact (s.insideU i (lower k) (upper k)) ((s.pos k).last i)
            (s.pos k).liquidity := by
  obtain ⟨hd128, hck, s1, flL, flU, L', fees0, fees1, fa, δ, act, c0, c1, hT, hP, hF, hδ0, hδ,
    hD, rfl, rfl⟩ := modifyLiquidity_spec h
  clear h
  refine ⟨hck, ?_⟩
  have hlh : lower k ≠ upper k := by have := hck.1; omega
  -- `Position.update`
  have hPU : (L' : Int) = (s1.pos k).liquidity + d ∧
      fees0 = feesOwed (wrapU 256 (s1.insideU 0 (lower k) (upper k)))
        (wrapU 256 (s1.pos k).last0) (s1.pos k).liquidity ∧
      fees1 = feesOwed (wrapU 256 (s1.insideU 1 (lower k) (upper k)))
        (wrapU 256 (s1.pos k).last1) (s1.pos k).liquidity := by
    unfold positionUpdate at hP
    dsimp only at hP
    by_cases hd0 : d = 0
    · rw [if_pos hd0] at hP
      by_cases hL0 : (s1.pos k).liquidity = 0
      · rw [if_pos hL0] at hP; exact absurd hP nofun
      · rw [if_neg hL0, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        exact ⟨by omega, rfl, rfl⟩
    · rw [if_neg hd0] at hP
      generalize hA : LiquidityMath.addDelta (s1.pos k).liquidity d = A at hP
      cases A with
      | none => exact absurd hP nofun
      | some z =>
        rw [Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        exact ⟨(LiquidityMath.addDelta_eq hA).1, rfl, rfl⟩
  clear hP
  obtain ⟨hL'1, hf0, hf1⟩ := hPU
  have hLd : 0 ≤ ((s.pos k).liquidity : Int) + d := by
    have hpos : s1.pos = s.pos := by
      by_cases hd0 : d = 0
      · rw [if_neg (not_not.mpr hd0), Option.some.injEq, Prod.mk.injEq] at hT
        rw [← hT.1]
      · rw [if_pos hd0] at hT
        obtain ⟨gL, gU, rfl, -⟩ := updateTicks_eq hlh hT
        rfl
    rw [hpos] at hL'1; omega
  obtain ⟨hsp, htk, hg0, hg1, hpos, hlive, hliq, hbefore, hafter⟩ := ticked_own wf hlh hLd hT
  rw [hpos] at hL'1 hf0 hf1
  -- the principal amounts
  have hδi : ∀ i : Fin 2, (if i = 0 then δ.1 else δ.2)
      = principalSigned i d (lower k) (upper k) s.sqrtPrice s.tick := by
    intro i
    by_cases hd0 : d = 0
    · rw [(hδ0 hd0).1, hd0, principalSigned_zero]
      split <;> rfl
    · obtain ⟨hM, -⟩ := hδ hd0
      have hp0 : 0 < s.sqrtPrice := by
        have := wf.price.1; unfold minSqrtPrice at this; omega
      have hp1 : s.sqrtPrice < 2 ^ 160 := by
        have := wf.price.2; unfold maxSqrtPrice at this; omega
      have hd' : d.natAbs < 2 ^ 128 := by
        have := hd128; unfold InI at this; omega
      rw [hsp, htk] at hM
      obtain ⟨e0, e1⟩ := modifyLiquidityDelta_eq hp0 hp1 hd' (by rw [hM])
      by_cases hi : i = 0
      · rw [if_pos hi, e0, hi]
      · rw [if_neg hi, e1]
        have : i = 1 := by omega
        rw [this]
  clear hδ hδ0 hT
  -- the fee delta and the sum
  have hfa : fa = ((fees0 : Int), (fees1 : Int)) := by
    unfold feeDelta toInt128U at hF
    by_cases a : fees0 < 2 ^ 127
    · by_cases b : fees1 < 2 ^ 127
      · rw [if_pos a, if_pos b, Option.some.injEq] at hF; exact hF.symm
      · rw [if_pos a, if_neg b] at hF; exact absurd hF nofun
    · rw [if_neg a] at hF; exact absurd hF nofun
  have hc : c0 = δ.1 + fees0 ∧ c1 = δ.2 + fees1 := by
    unfold addDelta128 toInt128 at hD
    rw [hfa] at hD
    dsimp only at hD
    by_cases a : InI 128 (δ.1 + fees0)
    · by_cases b : InI 128 (δ.2 + fees1)
      · rw [if_pos a, if_pos b, Option.some.injEq, Prod.mk.injEq] at hD
        exact ⟨hD.1.symm, hD.2.symm⟩
      · rw [if_pos a, if_neg b] at hD; exact absurd hD nofun
    · rw [if_neg a] at hD; exact absurd hD nofun
  clear hD hF hfa
  refine ⟨L', ?_, ?_, hsp, ?_, ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · exact hL'1
  · dsimp only; rw [Function.update_self]
  · dsimp only
    split
    · rename_i hL; exact ⟨fun _ => hL, fun _ => Finset.mem_insert_self k _⟩
    · rename_i hL; exact ⟨fun hm => absurd hm (Finset.notMem_erase k _), fun h' => absurd h' hL⟩
  · dsimp only
    rw [hlive]
    split
    · exact Finset.erase_insert_eq_erase _ _
    · exact Finset.erase_idem
  · unfold Charge.protocol; split <;> rfl
  · intro hL'
    have hLd' : 0 < ((s.pos k).liquidity : Int) + d := by omega
    unfold Pool.insideU Pool.global
    dsimp only
    rw [hafter hLd' _ (Or.inl rfl), hafter hLd' _ (Or.inr rfl), Function.update_self]
    unfold Position.last
    by_cases hi : i = 0
    · subst hi; rfl
    · have : i = 1 := by omega
      subst this; rfl
  · refine ⟨if i = 0 then fees0 else fees1, ?_, ?_⟩
    · rw [← hδi i]
      unfold Charge.amount
      dsimp only
      by_cases hi : i = 0
      · rw [if_pos hi, if_pos hi, if_pos hi, hc.1]
      · rw [if_neg hi, if_neg hi, if_neg hi, hc.2]
    · by_cases hL : (s.pos k).liquidity = 0
      · rw [hL]
        unfold feesExact feesOwed at *
        rw [hf0, hf1, hL]
        split <;> simp only [Nat.mul_zero, Nat.zero_div, Nat.cast_zero, Nat.cast_ofNat, mul_zero,
          zero_div, le_refl]
      · have hL0 : 0 < (s.pos k).liquidity := Nat.pos_of_ne_zero hL
        have hk : k ∈ s.live := (wf.live k).mpr hL0
        have hsnap := wf.snapshot k hk i
        have e := feesOwed_le_feesExact (s.pos k).liquidity
          (wrapU_emod 256 (s.insideU i (lower k) (upper k)))
          (wrapU_emod 256 ((s.pos k).last i)) hsnap
        rw [hf0, hf1, hbefore hL0 0, hbefore hL0 1]
        by_cases hi : i = 0
        · rw [if_pos hi]; subst hi; exact e
        · rw [if_neg hi]
          have : i = 1 := by omega
          subst this; exact e

/-- **The delta law for `modifyLiquidity`** (fact (i)): on each side, the potential afterwards
plus the protocol's share (none) is at most the potential before plus the charge the operation
returns. -/
theorem modifyLiquidity_law {s s' : Pool K} {k : K} {d : Int} {c : Charge} (wf : WellFormed s)
    (h : modifyLiquidity s k d = some (s', c)) (i : Fin 2) :
    s'.potential i + c.protocol i ≤ s.potential i + c.amount i := by
  obtain ⟨hck, L', hL', hpk, hsp, hlive', herase, hall⟩ := modifyLiquidity_own wf h
  obtain ⟨hprot, hsnap, fees, hamt, hfee⟩ := hall i
  rw [hprot, hamt, Nat.cast_zero, add_zero]
  have hsplit' := potential_split (s := s') i k (fun hk => Pool.value_zero i (by
    have := hlive'.not.mp hk; omega))
  have hsplit := potential_split (s := s) i k (fun hk => Pool.value_zero i (by
    have := (wf.live k).not.mp hk; omega))
  have hrest : ∑ x ∈ s'.live.erase k, s'.value i x = ∑ x ∈ s.live.erase k, s.value i x := by
    rw [herase]
    apply Finset.sum_congr rfl
    intro x hx
    obtain ⟨hne, hx'⟩ := Finset.mem_erase.mp hx
    obtain ⟨hp, -, hin⟩ := modifyLiquidity_frame wf h hx' hne
    unfold Pool.value
    rw [hp, hin i, hsp]
  have hLd : 0 ≤ ((s.pos k).liquidity : Int) + d := by omega
  have hnat : (((s.pos k).liquidity : Int) + d).toNat = L' := by omega
  have hown : s'.value i k = principalAt i (((s.pos k).liquidity : Int) + d).toNat (lower k)
      (upper k) s.sqrtPrice + feesExact ((s'.pos k).last i) ((s'.pos k).last i)
      (((s.pos k).liquidity : Int) + d).toNat := by
    unfold Pool.value
    rw [hpk, hsp, hnat]
    by_cases hL0 : 0 < L'
    · rw [hsnap hL0]
    · have : L' = 0 := by omega
      rw [this, feesExact_self]
      unfold feesExact
      rw [Nat.cast_zero, mul_zero, zero_div]
  have hv : s.value i k = principalAt i (s.pos k).liquidity (lower k) (upper k) s.sqrtPrice
      + feesExact (s.insideU i (lower k) (upper k)) ((s.pos k).last i) (s.pos k).liquidity := rfl
  have hp0 : 0 < s.sqrtPrice := by
    have := wf.price.1; unfold minSqrtPrice at this; omega
  have key := own_term_le i (x := (s'.pos k).last i) hck wf.tickRange.1 wf.tickRange.2
    wf.tickPrice.1 wf.tickPrice.2 hp0 hLd hfee
  rw [hsplit', hsplit, hrest, hown, hv]
  push_cast
  linarith

end Blanc.CL.Model
