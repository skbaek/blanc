import Blanc.CL.Model.Ops
import Blanc.CL.Model.ModifyLaw


/-!
# `modifyLiquidity`: what it writes, and the frame

`modifyLiquidity_spec` reads off a returning `modifyLiquidity` every intermediate value: the ticks
update, `Position.update`, the fee delta, the principal amounts and active liquidity, the charge,
and the resulting pool as a record over the pool after the ticks update.

`modifyLiquidity_frame`: for a live position other than the one changed, its record and the
unwrapped growth inside its range are unchanged. A tick a live position uses has gross liquidity
before and after (the changed position's own liquidity after the change is nonnegative), so it is
neither initialised nor cleared.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-! ### `updateTick`, `updateTicks`, clears -/

/-- The record `updateTick` writes at `t`. -/
def updatedTick (s : Pool K) (t d : Int) (upper : Bool) (g : Nat) : Tick :=
  ⟨g, if upper then (s.ticks t).net - d else (s.ticks t).net + d,
    if (s.ticks t).gross = 0 ∧ t ≤ s.tick then s.global0 else (s.ticks t).out0,
    if (s.ticks t).gross = 0 ∧ t ≤ s.tick then s.global1 else (s.ticks t).out1⟩

theorem updateTick_spec {s a : Pool K} {t d : Int} {upper fl : Bool} {g : Nat}
    (h : updateTick s t d upper = some (a, fl, g)) :
    a = { s with ticks := Function.update s.ticks t (updatedTick s t d upper g) } ∧
    (g : Int) = (s.ticks t).gross + d ∧ g < 2 ^ 128 ∧
    InI 128 (if upper then (s.ticks t).net - d else (s.ticks t).net + d) ∧
    fl = (decide (g = 0) != decide ((s.ticks t).gross = 0)) := by
  unfold updateTick at h
  dsimp only at h
  generalize hA : LiquidityMath.addDelta (s.ticks t).gross d = A at h
  generalize hN : checkedI 128 (if upper then (s.ticks t).net - d else (s.ticks t).net + d) = N at h
  cases A with
  | none => exact absurd h (nofun)
  | some gA =>
    cases N with
    | none => exact absurd h (nofun)
    | some n =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hg1, hg2⟩ := LiquidityMath.addDelta_eq hA
      unfold checkedI at hN
      by_cases hin : InI 128 (if upper then (s.ticks t).net - d else (s.ticks t).net + d)
      · rw [if_pos hin, Option.some.injEq] at hN
        subst hN
        exact ⟨rfl, hg1, hg2, hin, rfl⟩
      · rw [if_neg hin] at hN
        exact absurd hN (nofun)

theorem updateTicks_spec {s b : Pool K} {lo hi d : Int} {flL flU : Bool}
    (h : updateTicks s lo hi d = some (b, flL, flU)) :
    ∃ (a : Pool K) (gL gU : Nat), updateTick s lo d false = some (a, flL, gL) ∧
      updateTick a hi d true = some (b, flU, gU) ∧
      ¬ (0 ≤ d ∧ (maxLiquidityPerTick s.tickSpacing < gL ∨ maxLiquidityPerTick s.tickSpacing < gU)) ∧
      ¬ ((flL ∧ lo % s.tickSpacing ≠ 0) ∨ (flU ∧ hi % s.tickSpacing ≠ 0)) := by
  unfold updateTicks at h
  generalize hA : updateTick s lo d false = A at h
  cases A with
  | none => exact absurd h (nofun)
  | some x =>
    obtain ⟨a, fL, gL⟩ := x
    dsimp only at h
    generalize hB : updateTick a hi d true = B at h
    cases B with
    | none => exact absurd h (nofun)
    | some y =>
      obtain ⟨b', fU, gU⟩ := y
      dsimp only at h
      by_cases h1 : 0 ≤ d ∧ (maxLiquidityPerTick s.tickSpacing < gL ∨
          maxLiquidityPerTick s.tickSpacing < gU)
      · rw [if_pos h1] at h; exact absurd h (nofun)
      rw [if_neg h1] at h
      by_cases h2 : (fL = true ∧ lo % s.tickSpacing ≠ 0) ∨ (fU = true ∧ hi % s.tickSpacing ≠ 0)
      · rw [if_pos h2] at h; exact absurd h (nofun)
      rw [if_neg h2, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨a, gL, gU, by first | rfl | exact hA, by first | rfl | exact hB, h1, h2⟩

/-- The tick records after `modifyLiquidity`'s clears. -/
def clearedTicks (d : Int) (flL flU : Bool) (lo hi : Int) (ts : Int → Tick) : Int → Tick :=
  fun t => if d < 0 ∧ ((flL ∧ t = lo) ∨ (flU ∧ t = hi)) then default else ts t

theorem clears_eq (b : Bool) (t : Int) (x : Pool K) :
    (if b then fun x => clearTick x t else id) x
      = { x with ticks := fun u => if b ∧ u = t then default else x.ticks u } := by
  cases b
  · simp only [Bool.false_eq_true, ite_false, id, false_and]
  · simp only [ite_true, clearTick, true_and]
    congr 1
    funext u
    unfold Function.update
    split <;> rename_i hu
    · subst hu; rfl
    · rfl

theorem clears_all (d : Int) (flL flU : Bool) (lo hi : Int) (x : Pool K) :
    (if d < 0 then
        (if flU then fun x => clearTick x hi else id) ((if flL then fun x => clearTick x lo else id) x)
      else x)
      = { x with ticks := clearedTicks d flL flU lo hi x.ticks } := by
  rw [clears_eq, clears_eq]
  unfold clearedTicks
  by_cases hd : d < 0
  · simp only [hd, if_true, true_and]
    congr 1
    funext u
    by_cases h1 : flU = true ∧ u = hi
    · rw [if_pos h1, if_pos (Or.inr h1)]
    · rw [if_neg h1]
      by_cases h2 : flL = true ∧ u = lo
      · rw [if_pos h2, if_pos (Or.inl h2)]
      · rw [if_neg h2, if_neg (by tauto)]
  · simp only [hd, if_false, false_and]

/-! ### The operation read off -/

/-- **`modifyLiquidity` read off.** Every intermediate value of a returning call. -/
theorem modifyLiquidity_spec {s s' : Pool K} {k : K} {d : Int} {c : Charge}
    (h : modifyLiquidity s k d = some (s', c)) :
    InI 128 d ∧ checkTicks (lower k) (upper k) ∧
    ∃ (s1 : Pool K) (flL flU : Bool) (L' fees0 fees1 : Nat) (fa δ : Int × Int) (act : Nat)
      (c0 c1 : Int),
      (if d ≠ 0 then updateTicks s (lower k) (upper k) d else some (s, false, false))
        = some (s1, flL, flU) ∧
      positionUpdate (s1.pos k).liquidity d (wrapU 256 (s1.insideU 0 (lower k) (upper k)))
          (wrapU 256 (s1.insideU 1 (lower k) (upper k))) (wrapU 256 (s1.pos k).last0)
          (wrapU 256 (s1.pos k).last1) = some (L', fees0, fees1) ∧
      feeDelta fees0 fees1 = some fa ∧
      (d = 0 → δ = (0, 0) ∧ act = s1.liquidity) ∧
      (d ≠ 0 → modifyLiquidityDelta s1.tick (lower k) (upper k) s1.sqrtPrice d = some δ ∧
        modifyLiquidityActive s1.tick (lower k) (upper k) s1.liquidity d = some act) ∧
      addDelta128 δ fa = some (c0, c1) ∧
      c = ⟨-c0, -c1, 0, 0⟩ ∧
      s' = { s1 with
        pos := Function.update s1.pos k
          ⟨L', s1.insideU 0 (lower k) (upper k), s1.insideU 1 (lower k) (upper k)⟩,
        live := if 0 < L' then insert k s1.live else s1.live.erase k,
        ticks := clearedTicks d flL flU (lower k) (upper k) s1.ticks,
        liquidity := act } := by
  unfold modifyLiquidity at h
  simp only [clears_all] at h
  by_cases hc : ¬ InI 128 d ∨ ¬ checkTicks (lower k) (upper k)
  · rw [if_pos hc] at h; exact absurd h (nofun)
  rw [if_neg hc] at h
  refine ⟨by tauto, by tauto, ?_⟩
  generalize hT : (if d ≠ 0 then updateTicks s (lower k) (upper k) d else some (s, false, false))
    = T at h
  cases T with
  | none => exact absurd h (nofun)
  | some x =>
  obtain ⟨s1, flL, flU⟩ := x
  dsimp only at h
  generalize hP : positionUpdate (s1.pos k).liquidity d
      (wrapU 256 (s1.insideU 0 (lower k) (upper k)))
      (wrapU 256 (s1.insideU 1 (lower k) (upper k))) (wrapU 256 (s1.pos k).last0)
      (wrapU 256 (s1.pos k).last1) = P at h
  cases P with
  | none => exact absurd h (nofun)
  | some y =>
  obtain ⟨L', fees0, fees1⟩ := y
  dsimp only at h
  generalize hF : feeDelta fees0 fees1 = F at h
  cases F with
  | none => exact absurd h (nofun)
  | some fa =>
  dsimp only at h
  refine ⟨s1, flL, flU, L', fees0, fees1, fa, ?_⟩
  by_cases hd0 : d = 0
  · rw [if_pos hd0] at h
    dsimp only at h
    generalize hD : addDelta128 (0, 0) fa = D at h
    cases D with
    | none => exact absurd h nofun
    | some z =>
    obtain ⟨c0, c1⟩ := z
    dsimp only at h
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨(0, 0), s1.liquidity, c0, c1, rfl, hP, hF, fun _ => ⟨rfl, rfl⟩,
      fun h' => absurd hd0 h', hD, rfl, rfl⟩
  · rw [if_neg hd0] at h
    generalize hM : modifyLiquidityDelta s1.tick (lower k) (upper k) s1.sqrtPrice d = M at h
    generalize hA : modifyLiquidityActive s1.tick (lower k) (upper k) s1.liquidity d = A at h
    cases M with
    | none => exact absurd h nofun
    | some δ =>
    cases A with
    | none => exact absurd h nofun
    | some act =>
    dsimp only at h
    generalize hD : addDelta128 δ fa = D at h
    cases D with
    | none => exact absurd h nofun
    | some z =>
    obtain ⟨c0, c1⟩ := z
    dsimp only at h
    rw [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨δ, act, c0, c1, rfl, hP, hF, fun h' => absurd h' hd0, fun _ => ⟨rfl, rfl⟩, hD, rfl, rfl⟩

/-! ### The ticks update as a record -/

theorem updatedTick_congr {s a : Pool K} {t d : Int} {upper : Bool} {g : Nat}
    (ht : a.ticks t = s.ticks t) (htk : a.tick = s.tick) (h0 : a.global0 = s.global0)
    (h1 : a.global1 = s.global1) : updatedTick a t d upper g = updatedTick s t d upper g := by
  unfold updatedTick; rw [ht, htk, h0, h1]

theorem updatedTick_update {s : Pool K} {lo hi d : Int} {u : Bool} {g : Nat} (hlh : lo ≠ hi)
    (r : Tick) :
    updatedTick { s with ticks := Function.update s.ticks lo r } hi d u g
      = updatedTick s hi d u g := by
  unfold updatedTick
  dsimp only
  simp only [Function.update_of_ne (Ne.symm hlh)]

/-- **The ticks update read off**: both records written, the rest of the pool unchanged. -/
theorem updateTicks_eq {s s1 : Pool K} {lo hi d : Int} {flL flU : Bool} (hlh : lo ≠ hi)
    (h : updateTicks s lo hi d = some (s1, flL, flU)) :
    ∃ gL gU : Nat,
      s1 = { s with ticks := Function.update (Function.update s.ticks lo
        (updatedTick s lo d false gL)) hi (updatedTick s hi d true gU) } ∧
      (gL : Int) = (s.ticks lo).gross + d ∧ (gU : Int) = (s.ticks hi).gross + d ∧
      gL < 2 ^ 128 ∧ gU < 2 ^ 128 ∧
      InI 128 ((s.ticks lo).net + d) ∧ InI 128 ((s.ticks hi).net - d) ∧
      flL = (decide (gL = 0) != decide ((s.ticks lo).gross = 0)) ∧
      flU = (decide (gU = 0) != decide ((s.ticks hi).gross = 0)) ∧
      ¬ (0 ≤ d ∧ (maxLiquidityPerTick s.tickSpacing < gL ∨ maxLiquidityPerTick s.tickSpacing < gU)) ∧
      ¬ ((flL ∧ lo % s.tickSpacing ≠ 0) ∨ (flU ∧ hi % s.tickSpacing ≠ 0)) := by
  obtain ⟨a, gL, gU, hA, hB, hcap, hal⟩ := updateTicks_spec h
  obtain ⟨rfl, hgL, hgL', hnL, hfL⟩ := updateTick_spec hA
  obtain ⟨rfl, hgU, hgU', hnU, hfU⟩ := updateTick_spec hB
  clear hA hB h
  have hhi : (Function.update s.ticks lo (updatedTick s lo d false gL)) hi = s.ticks hi :=
    Function.update_of_ne (Ne.symm hlh) _ _
  dsimp only at hgU hnU hfU
  simp only [hhi] at hgU hnU hfU
  refine ⟨gL, gU, ?_, hgL, hgU, hgL', hgU', ?_, ?_, hfL, hfU, hcap, hal⟩
  · rw [updatedTick_update hlh]
  · simpa only [Bool.false_eq_true, ite_false] using hnL
  · simpa only [ite_true] using hnU

/-! ### The frame -/

/-- A liquidity change preserves the current tick, global growth and the outside
growth at every tick that carries gross liquidity both before and after it. The
two ends of the range being read need not belong to the same live position. -/
theorem modifyLiquidity_growth_fields {s s' : Pool K} {k : K} {d : Int} {c : Charge}
    (h : modifyLiquidity s k d = some (s', c)) :
    s'.tick = s.tick ∧ (∀ i, s'.global i = s.global i) ∧
      ∀ t, 0 < (s.ticks t).gross → 0 < (s'.ticks t).gross → ∀ i, (s'.ticks t).out i = (s.ticks t).out i := by
  obtain ⟨_, checked, s1, flL, flU, L', _, _, _, _, act, _, _, steps, _, _, _, _, _, _, rfl⟩ :=
    modifyLiquidity_spec h
  by_cases hd : d = 0
  · subst d
    simp only [ne_eq, not_true_eq_false, ite_false, Option.some.injEq, Prod.mk.injEq] at steps
    obtain ⟨rfl, rfl, rfl⟩ := steps
    exact ⟨rfl, fun _ => rfl, fun _ _ _ _ => rfl⟩
  rw [ite_eq_left hd] at steps
  have distinct : lower k ≠ upper k := ne_of_lt checked.1
  obtain ⟨gL, gU, rfl, _⟩ := updateTicks_eq distinct steps
  refine ⟨rfl, fun _ => rfl, fun t before after i => ?_⟩
  dsimp only at after ⊢
  unfold clearedTicks at after ⊢
  split
  · rename_i cleared
    rw [ite_eq_left cleared] at after
    exact absurd after (Nat.lt_irrefl 0)
  · by_cases upper : t = upper k
    · subst t
      rw [Function.update_self]
      unfold updatedTick Tick.out
      simp only [Nat.ne_of_gt before, false_and, ite_false]
    · rw [Function.update_of_ne upper]
      by_cases lower : t = lower k
      · subst t
        rw [Function.update_self]
        unfold updatedTick Tick.out
        simp only [Nat.ne_of_gt before, false_and, ite_false]
      · rw [Function.update_of_ne lower]

/-- The fee growth inside any range with continuously initialised endpoints is
unchanged by one model liquidity change. -/
theorem modifyLiquidity_growth_inside {s s' : Pool K} {k : K} {d : Int} {c : Charge}
    (h : modifyLiquidity s k d = some (s', c)) {lo hi : Int}
    (loBefore : 0 < (s.ticks lo).gross) (hiBefore : 0 < (s.ticks hi).gross)
    (loAfter : 0 < (s'.ticks lo).gross) (hiAfter : 0 < (s'.ticks hi).gross) (i : Fin 2) :
    s'.insideU i lo hi = s.insideU i lo hi := by
  obtain ⟨tick, global, outside⟩ := modifyLiquidity_growth_fields h
  unfold Pool.insideU
  rw [tick, global, outside lo loBefore loAfter, outside hi hiBefore hiAfter]

/-- A tick two distinct positions use carries both their liquidities. -/
theorem gross_ge {s : Pool K} (wf : WellFormed s) {k k' : K} {t : Int} (hk' : k' ∈ s.live)
    (hne : k' ≠ k) (hk't : lower k' = t ∨ upper k' = t) (hkt : lower k = t ∨ upper k = t) :
    ((s.pos k').liquidity : Int) + (s.pos k).liquidity ≤ (s.ticks t).gross := by
  let f : K → Int := fun x =>
    (if lower x = t then ((s.pos x).liquidity : Int) else 0)
      + (if upper x = t then ((s.pos x).liquidity : Int) else 0)
  have hg : ((s.ticks t).gross : Int) = ∑ x ∈ s.live, f x := by
    rw [wf.gross t]
    unfold Pool.liqSum
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  have hf0 : ∀ x, 0 ≤ f x := fun x => by
    dsimp only [f]; split_ifs <;> omega
  have hfx : ∀ x, (lower x = t ∨ upper x = t) → ((s.pos x).liquidity : Int) ≤ f x := fun x hx => by
    dsimp only [f]; split_ifs <;> omega
  rw [hg]
  by_cases hk : k ∈ s.live
  · have hsub : ({k', k} : Finset K) ⊆ s.live := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hk'
      · exact hk
    have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf0 x)
    rw [Finset.sum_pair hne] at this
    have := hfx k' hk't
    have := hfx k hkt
    omega
  · have hL : (s.pos k).liquidity = 0 := by have := (wf.live k).not.mp hk; omega
    have := Finset.single_le_sum (fun x _ => hf0 x) hk'
    have := hfx k' hk't
    rw [hL]
    omega

/-- **The frame of `modifyLiquidity`.** For a live position other than the one changed: its
record is unchanged, it stays live, and the unwrapped growth inside its range on each side is
unchanged. -/
theorem modifyLiquidity_frame {s s' : Pool K} {k : K} {d : Int} {c : Charge} (wf : WellFormed s)
    (h : modifyLiquidity s k d = some (s', c)) {k' : K} (hk' : k' ∈ s.live) (hne : k' ≠ k) :
    s'.pos k' = s.pos k' ∧ k' ∈ s'.live ∧
      ∀ i, s'.insideU i (lower k') (upper k') = s.insideU i (lower k') (upper k') := by
  obtain ⟨_, hck, s1, flL, flU, L', fees0, fees1, fa, δ, act, c0, c1, hT, hP, -, -, -, -, -, hs'⟩ :=
    modifyLiquidity_spec h
  clear h
  have hlh : lower k ≠ upper k := by have := hck.1; omega
  -- what holds whatever `d` is: the fields other than ticks, and the ticks off `lower k`, `upper k`
  have hs1 : s1.tick = s.tick ∧ s1.global0 = s.global0 ∧ s1.global1 = s.global1 ∧
      s1.pos = s.pos ∧ s1.live = s.live ∧
      ∀ t, (lower k' = t ∨ upper k' = t) → ∀ i,
        (clearedTicks d flL flU (lower k) (upper k) s1.ticks t).out i = (s.ticks t).out i := by
    clear hs'
    by_cases hd0 : d = 0
    · rw [if_neg (not_not.mpr hd0), Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hT
      obtain ⟨rfl, rfl, rfl⟩ := hT
      refine ⟨rfl, rfl, rfl, rfl, rfl, fun t _ i => ?_⟩
      unfold clearedTicks
      rw [if_neg (by omega)]
    rw [if_pos hd0] at hT
    obtain ⟨gL, gU, rfl, hgL, hgU, -, -, -, -, hfL, hfU, -, -⟩ := updateTicks_eq hlh hT
    clear hT
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun t ht i => ?_⟩
    -- the changed position keeps a nonnegative liquidity
    have hLd : 0 ≤ ((s.pos k).liquidity : Int) + d := by
      unfold positionUpdate at hP
      dsimp only at hP
      rw [if_neg hd0] at hP
      generalize hA : LiquidityMath.addDelta ((s.pos k).liquidity) d = A at hP
      cases A with
      | none => exact absurd hP nofun
      | some z => have := (LiquidityMath.addDelta_eq hA).1; omega
    clear hP
    have hpos : 0 < (s.pos k').liquidity := (wf.live k').mp hk'
    unfold clearedTicks
    dsimp only
    by_cases htl : t = lower k ∨ t = upper k
    · have hkt : lower k = t ∨ upper k = t := htl.imp Eq.symm Eq.symm
      have hg := gross_ge wf hk' hne ht hkt
      rcases htl with rfl | rfl
      · have hgL0 : gL ≠ 0 := by omega
        have hg0 : (s.ticks (lower k)).gross ≠ 0 := by omega
        have hf : flL = false := by
          rw [hfL]; simp only [hgL0, hg0, decide_false, bne_self_eq_false]
        have hnc : ¬ (d < 0 ∧ ((flL = true ∧ lower k = lower k) ∨ (flU = true ∧ lower k = upper k))) := by
          rintro ⟨-, ⟨hc, -⟩ | ⟨-, hc⟩⟩
          · rw [hf] at hc; exact Bool.false_ne_true hc
          · exact hlh hc
        rw [if_neg hnc, Function.update_of_ne hlh, Function.update_self]
        unfold updatedTick Tick.out
        simp only [hg0, false_and, ite_false]
      · have hgU0 : gU ≠ 0 := by omega
        have hg0 : (s.ticks (upper k)).gross ≠ 0 := by omega
        have hf : flU = false := by
          rw [hfU]; simp only [hgU0, hg0, decide_false, bne_self_eq_false]
        have hnc : ¬ (d < 0 ∧ ((flL = true ∧ upper k = lower k) ∨ (flU = true ∧ upper k = upper k))) := by
          rintro ⟨-, ⟨-, hc⟩ | ⟨hc, -⟩⟩
          · exact hlh hc.symm
          · rw [hf] at hc; exact Bool.false_ne_true hc
        rw [if_neg hnc, Function.update_self]
        unfold updatedTick Tick.out
        simp only [hg0, false_and, ite_false]
    · have h1 : t ≠ lower k := fun e => htl (Or.inl e)
      have h2 : t ≠ upper k := fun e => htl (Or.inr e)
      have hnc : ¬ (d < 0 ∧ ((flL = true ∧ t = lower k) ∨ (flU = true ∧ t = upper k))) := by
        rintro ⟨-, ⟨-, hc⟩ | ⟨-, hc⟩⟩
        · exact h1 hc
        · exact h2 hc
      rw [if_neg hnc, Function.update_of_ne h2, Function.update_of_ne h1]
  obtain ⟨htk, hg0, hg1, hpos, hlive, hout⟩ := hs1
  clear hT hP
  subst hs'
  refine ⟨?_, ?_, fun i => ?_⟩
  · dsimp only
    rw [Function.update_of_ne hne, hpos]
  · dsimp only
    rw [hlive]
    split
    · exact Finset.mem_insert_of_mem hk'
    · exact Finset.mem_erase.mpr ⟨hne, hk'⟩
  · unfold Pool.insideU Pool.global
    dsimp only
    rw [hout _ (Or.inl rfl), hout _ (Or.inr rfl), htk, hg0, hg1]

end Blanc.CL.Model
