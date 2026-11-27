import Blanc.CL.Model.ModifyLiquidityLaw
import Blanc.CL.Model.OpsWF

/-!
# A liquidity change keeps the storage facts

`modifyLiquidity_wellFormed`: a returning `modifyLiquidity` from a well-formed pool leaves a
well-formed pool with the same fee fields. The changed position's liquidity moves by `d`, so every
in-range, lower-end and upper-end sum moves by `d` when the position counts in it (`liqSum_shift`);
each of its two ticks moves its gross liquidity by `d` (and its net by `±d`), is cleared exactly
when that gross reaches zero, is aligned when it becomes initialised (`flipTick`'s check), and
stays below `2^127` (an addition is capped by `maxLiquidityPerTick`, which is below `2^127` for
every valid spacing: `maxLiquidityPerTick_lt`). The snapshots come from `modifyLiquidity_own` and
`modifyLiquidity_frame`.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-- **The per-tick cap is below `2^127`** for every valid spacing (at least two usable ticks). -/
theorem maxLiquidityPerTick_lt {sp : Int} (h1 : 1 ≤ sp) (h2 : sp ≤ 32767) :
    maxLiquidityPerTick sp < 2 ^ 127 := by
  unfold maxLiquidityPerTick
  dsimp only
  have a : 1 ≤ Int.tdiv 887272 sp := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by norm_num only)]
    exact (Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
  have b : Int.tdiv (-887272) sp = -Int.tdiv 887272 sp := Int.neg_tdiv _ _
  have c : 2 ≤ (Int.tdiv 887272 sp - (Int.tdiv (-887272) sp
      - if Int.tmod (-887272) sp < 0 then 1 else 0) + 1).toNat := by
    split <;> omega
  calc (2 ^ 128 - 1) / _ ≤ (2 ^ 128 - 1) / 2 := Nat.div_le_div_left c (by norm_num only)
    _ < 2 ^ 127 := by norm_num only

theorem flip_iff {fl : Bool} {a b : Nat} (h : fl = (decide (a = 0) != decide (b = 0))) :
    fl = true ↔ ¬ (a = 0 ↔ b = 0) := by
  subst h
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp only [ha, hb, decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true,
      Bool.bne_true, Bool.bne_false, Bool.not_false, Bool.not_true, iff_self, not_true_eq_false,
      iff_false, true_iff, not_false_eq_true, false_iff, Bool.true_bne, Bool.false_bne]

/-- **The sums over live positions after one position's liquidity changes.** -/
theorem liqSum_shift {s s' : Pool K} (wf : WellFormed s) {k : K} {L' : Nat}
    (hpos : ∀ x, x ≠ k → (s'.pos x).liquidity = (s.pos x).liquidity)
    (hk : (s'.pos k).liquidity = L')
    (hlive : s'.live = if 0 < L' then insert k s.live else s.live.erase k)
    (P : K → Prop) [DecidablePred P] :
    s'.liqSum P = s.liqSum P + (if P k then (L' : Int) - (s.pos k).liquidity else 0) := by
  unfold Pool.liqSum
  rw [Finset.sum_filter, Finset.sum_filter]
  let f : K → Int := fun x => if P x then ((s.pos x).liquidity : Int) else 0
  let f' : K → Int := fun x => if P x then ((s'.pos x).liquidity : Int) else 0
  show ∑ x ∈ s'.live, f' x = ∑ x ∈ s.live, f x + _
  have hS : ∀ g : K → Int, ∑ x ∈ insert k s.live, g x = g k + ∑ x ∈ s.live.erase k, g x := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_insert_self k s.live), Finset.erase_insert_eq_erase]
  have e1 : ∑ x ∈ s.live, f x = ∑ x ∈ insert k s.live, f x := by
    by_cases hk' : k ∈ s.live
    · rw [Finset.insert_eq_of_mem hk']
    · rw [Finset.sum_insert hk']
      have : (s.pos k).liquidity = 0 := Nat.eq_zero_of_not_pos (fun h => hk' ((wf.live k).mpr h))
      show _ = (if P k then ((s.pos k).liquidity : Int) else 0) + _
      rw [this, Nat.cast_zero, ite_self, zero_add]
  have e2 : ∑ x ∈ s'.live, f' x = ∑ x ∈ insert k s.live, f' x := by
    rw [hlive]
    split
    · rfl
    · rename_i hL
      have hL0 : L' = 0 := by omega
      rw [hS]
      show _ = (if P k then ((s'.pos k).liquidity : Int) else 0) + _
      rw [hk, hL0, Nat.cast_zero, ite_self, zero_add]
  have e3 : ∑ x ∈ s.live.erase k, f' x = ∑ x ∈ s.live.erase k, f x := by
    apply Finset.sum_congr rfl
    intro x hx
    have := hpos x (Finset.ne_of_mem_erase hx)
    show (if P x then ((s'.pos x).liquidity : Int) else 0) = (if P x then ((s.pos x).liquidity : Int) else 0)
    rw [this]
  rw [e2, e1, hS, hS, e3]
  show (if P k then ((s'.pos k).liquidity : Int) else 0) + _
    = (if P k then ((s.pos k).liquidity : Int) else 0) + _ + _
  rw [hk]
  split <;> ring

/-- What a liquidity change does to one of its ticks. -/
structure TickMoved (sp t d : Int) (sign : Int) (old new : Tick) : Prop where
  gross : (new.gross : Int) = old.gross + d
  cleared : new.gross = 0 → new = default
  aligned : 0 < new.gross → t % sp = 0
  lt : new.gross < 2 ^ 127
  net : new.gross ≠ 0 → new.net = old.net + sign * d

theorem tickMoved_of {sp t d sign : Int} {old : Tick} {g : Nat} {fl : Bool} {n o0 o1 : Int}
    {cap : Nat} (hd : d ≠ 0) (hcap : cap < 2 ^ 127) (hold : old.gross < 2 ^ 127)
    (hal : 0 < old.gross → t % sp = 0) (hg : (g : Int) = old.gross + d)
    (hc : 0 ≤ d → g ≤ cap) (hfl : fl = (decide (g = 0) != decide (old.gross = 0)))
    (hfa : ¬ (fl = true ∧ t % sp ≠ 0)) (hn : n = old.net + sign * d) :
    TickMoved sp t d sign old
      (if d < 0 ∧ fl = true then default else ⟨g, n, o0, o1⟩) := by
  have hf := flip_iff hfl
  by_cases hcl : d < 0 ∧ fl = true
  · rw [if_pos hcl]
    have hg0 : g = 0 := by
      have := hf.mp hcl.2
      by_contra hne
      exact this ⟨fun h => absurd h hne, fun h => by omega⟩
    exact ⟨by show ((0 : Nat) : Int) = _; omega, fun _ => rfl,
      fun h => absurd h (Nat.lt_irrefl 0), by show (0 : Nat) < 2 ^ 127; norm_num only,
      fun h => absurd rfl h⟩
  · rw [if_neg hcl]
    refine ⟨hg, fun h => ?_, fun h => ?_, ?_, fun _ => hn⟩
    · exfalso
      change g = 0 at h
      by_cases hneg : d < 0
      · have hfl' : fl = false := by
          cases fl
          · rfl
          · exact absurd ⟨hneg, rfl⟩ hcl
        have : ¬ ¬ (g = 0 ↔ old.gross = 0) := fun hh => by
          rw [← hf] at hh; rw [hfl'] at hh; exact Bool.false_ne_true hh
        have := (not_not.mp this).mp h
        omega
      · omega
    · change 0 < g at h
      by_cases h0 : old.gross = 0
      · have : fl = true := hf.mpr (fun hh => by have := hh.mpr h0; omega)
        by_contra hm
        exact hfa ⟨this, hm⟩
      · exact hal (Nat.pos_of_ne_zero h0)
    · change g < 2 ^ 127
      by_cases hneg : d < 0
      · omega
      · have := hc (by omega); omega

/-- **The ticks a liquidity change leaves**: every other tick as before; each of its two ticks
moved by `d` (`TickMoved`); nothing moved when `d = 0`. -/
theorem modify_ticks {s s1 : Pool K} (wf : WellFormed s) {lo hi d : Int} {flL flU : Bool}
    (hlh : lo < hi)
    (hT : (if d ≠ 0 then updateTicks s lo hi d else some (s, false, false)) = some (s1, flL, flU)) :
    s1 = { s with ticks := s1.ticks } ∧
    (∀ t, t ≠ lo → t ≠ hi → clearedTicks d flL flU lo hi s1.ticks t = s.ticks t) ∧
    (d ≠ 0 → TickMoved s.tickSpacing lo d 1 (s.ticks lo) (clearedTicks d flL flU lo hi s1.ticks lo) ∧
      TickMoved s.tickSpacing hi d (-1) (s.ticks hi) (clearedTicks d flL flU lo hi s1.ticks hi)) ∧
    (d = 0 → ∀ t, clearedTicks d flL flU lo hi s1.ticks t = s.ticks t) := by
  have hcapl := maxLiquidityPerTick_lt wf.spacing.1 wf.spacing.2
  by_cases hd : d = 0
  · rw [if_neg (not_not.mpr hd), Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hT
    obtain ⟨rfl, rfl, rfl⟩ := hT
    have hc : ∀ t, clearedTicks d false false lo hi s.ticks t = s.ticks t := fun t => by
      unfold clearedTicks; rw [if_neg (by omega)]
    exact ⟨rfl, fun t _ _ => hc t, fun h => absurd hd h, fun _ => hc⟩
  rw [if_pos hd] at hT
  obtain ⟨gL, gU, rfl, hgL, hgU, -, -, -, -, hfL, hfU, hcap, hal⟩ :=
    updateTicks_eq (ne_of_lt hlh) hT
  refine ⟨rfl, fun t h1 h2 => ?_, fun _ => ⟨?_, ?_⟩, fun h => absurd h hd⟩
  · unfold clearedTicks
    rw [if_neg (by tauto)]
    dsimp only
    rw [Function.update_of_ne h2, Function.update_of_ne h1]
  · have e : clearedTicks d flL flU lo hi (Function.update (Function.update s.ticks lo
        (updatedTick s lo d false gL)) hi (updatedTick s hi d true gU)) lo
        = if d < 0 ∧ flL = true then default else updatedTick s lo d false gL := by
      unfold clearedTicks
      rw [Function.update_of_ne (ne_of_lt hlh), Function.update_self]
      by_cases hc : d < 0 ∧ flL = true
      · rw [if_pos ⟨hc.1, Or.inl ⟨hc.2, rfl⟩⟩, if_pos hc]
      · rw [if_neg (fun h => hc ⟨h.1, h.2.elim (fun h' => h'.1)
            (fun h' => absurd h'.2 (ne_of_lt hlh))⟩), if_neg hc]
    dsimp only
    rw [e]
    unfold updatedTick
    exact tickMoved_of hd hcapl (wf.grossLt lo) (wf.aligned lo) hgL (fun h => by omega) hfL
      (fun h => hal (Or.inl h)) (by rw [if_neg Bool.false_ne_true]; ring)
  · have e : clearedTicks d flL flU lo hi (Function.update (Function.update s.ticks lo
        (updatedTick s lo d false gL)) hi (updatedTick s hi d true gU)) hi
        = if d < 0 ∧ flU = true then default else updatedTick s hi d true gU := by
      unfold clearedTicks
      rw [Function.update_self]
      by_cases hc : d < 0 ∧ flU = true
      · rw [if_pos ⟨hc.1, Or.inr ⟨hc.2, rfl⟩⟩, if_pos hc]
      · rw [if_neg (fun h => hc ⟨h.1, h.2.elim (fun h' => absurd h'.2 (ne_of_lt hlh).symm)
            (fun h' => h'.1)⟩), if_neg hc]
    dsimp only
    rw [e]
    unfold updatedTick
    exact tickMoved_of hd hcapl (wf.grossLt hi) (wf.aligned hi) hgU (fun h => by omega) hfU
      (fun h => hal (Or.inr h)) (by rw [if_pos rfl]; ring)

/-- **A liquidity change keeps the storage facts**, and leaves the fee fields as they were. -/
theorem modifyLiquidity_wellFormed {s s' : Pool K} {k : K} {d : Int} {c : Charge}
    (wf : WellFormed s) (h : modifyLiquidity s k d = some (s', c)) :
    WellFormed s' ∧ (FeesValid s → FeesValid s') := by
  obtain ⟨hck, L', hL', hpk, -, hlivek, -, hown⟩ := modifyLiquidity_own wf h
  have hframe := fun (k' : K) (hk' : k' ∈ s.live) (hne : k' ≠ k) =>
    modifyLiquidity_frame wf h hk' hne
  obtain ⟨-, -, s1, flL, flU, L'', fees0, fees1, fa, δ, act, c0, c1, hT, hP, -, hδ0, hδ, -, -, hs'⟩ :=
    modifyLiquidity_spec h
  have hlh : lower k < upper k := hck.1
  obtain ⟨hs1, hoth, hmov, hzero⟩ := modify_ticks wf hlh hT
  have hLL : L'' = L' := by
    rw [hs'] at hpk; dsimp only at hpk; rw [Function.update_self] at hpk; exact hpk
  subst hLL
  have e_sp : s'.sqrtPrice = s.sqrtPrice := by rw [hs', hs1]
  have e_tick : s'.tick = s.tick := by rw [hs', hs1]
  have e_spc : s'.tickSpacing = s.tickSpacing := by rw [hs', hs1]
  have e_g : ∀ i, s'.global i = s.global i := fun i => by rw [hs', hs1]; rfl
  have e_liq : s'.liquidity = act := by rw [hs']
  have e_ticks : s'.ticks = clearedTicks d flL flU (lower k) (upper k) s1.ticks := by rw [hs']
  have e_pos : ∀ x, x ≠ k → s'.pos x = s.pos x := fun x hx => by
    rw [hs']; dsimp only; rw [Function.update_of_ne hx, hs1]
  have e_live : s'.live = if 0 < L'' then insert k s.live else s.live.erase k := by
    rw [hs', hs1]
  have e_fee : s'.protocolFee = s.protocolFee ∧ s'.lpFee = s.lpFee := by
    rw [hs', hs1]; exact ⟨rfl, rfl⟩
  have h1tick : s1.tick = s.tick := by rw [hs1]
  have h1liq : s1.liquidity = s.liquidity := by rw [hs1]
  -- the new liquidity and the active liquidity
  have hL'lt : L'' < 2 ^ 128 := by
    unfold positionUpdate at hP
    dsimp only at hP
    split at hP
    · split at hP
      · cases hP
      · rw [Option.some.injEq, Prod.mk.injEq] at hP
        rw [← hP.1, hs1]; exact wf.liquidityLt k
    · obtain ⟨x, hx, hx'⟩ := Option.map_eq_some_iff.mp hP
      rw [Prod.mk.injEq] at hx'
      rw [← hx'.1]; exact (LiquidityMath.addDelta_eq hx).2
  have hact : (act : Int) = s.liquidity
      + (if lower k ≤ s.tick ∧ s.tick < upper k then d else 0) ∧ act < 2 ^ 128 := by
    by_cases hd : d = 0
    · obtain ⟨-, ha⟩ := hδ0 hd
      rw [ha, h1liq, hd]; exact ⟨by split <;> omega, wf.activeLt⟩
    · obtain ⟨-, ha⟩ := hδ hd
      unfold modifyLiquidityActive at ha
      rw [h1tick, h1liq] at ha
      by_cases hc : d ≠ 0 ∧ lower k ≤ s.tick ∧ s.tick < upper k
      · rw [if_pos hc] at ha
        obtain ⟨a1, a2⟩ := LiquidityMath.addDelta_eq ha
        rw [if_pos hc.2]; exact ⟨a1, a2⟩
      · rw [if_neg hc, Option.some.injEq] at ha
        rw [← ha, if_neg (fun h' => hc ⟨hd, h'⟩)]; exact ⟨by omega, wf.activeLt⟩
  have hpos' : ∀ x, x ≠ k → (s'.pos x).liquidity = (s.pos x).liquidity :=
    fun x hx => by rw [e_pos x hx]
  have hshift := fun (P : K → Prop) (_ : DecidablePred P) =>
    liqSum_shift wf hpos' hpk e_live P
  have hdL : (L'' : Int) - (s.pos k).liquidity = d := by omega
  have hmem : ∀ x, x ≠ k → (x ∈ s'.live ↔ x ∈ s.live) := fun x hx => by
    rw [e_live]; split
    · rw [Finset.mem_insert]; exact ⟨fun h' => h'.resolve_left hx, Or.inr⟩
    · rw [Finset.mem_erase]; exact ⟨fun h' => h'.2, fun h' => ⟨hx, h'⟩⟩
  -- the ticks
  have hgross : ∀ t, ((s'.ticks t).gross : Int)
      = s'.liqSum (fun x => lower x = t) + s'.liqSum (fun x => upper x = t) := by
    intro t
    have hg0 := wf.gross t
    rw [hshift, hshift, hdL, e_ticks]
    by_cases hd : d = 0
    · rw [hzero hd t]; split_ifs <;> omega
    by_cases htl : t = lower k
    · subst htl
      rw [(hmov hd).1.gross, if_pos rfl, if_neg (ne_of_gt hlh)]; omega
    by_cases htu : t = upper k
    · subst htu
      rw [(hmov hd).2.gross, if_neg (ne_of_lt hlh), if_pos rfl]; omega
    rw [hoth t htl htu, if_neg (Ne.symm htl), if_neg (Ne.symm htu)]; omega
  refine ⟨⟨by rw [e_spc]; exact wf.spacing, by rw [e_sp]; exact wf.price,
    by rw [e_tick]; exact wf.tickRange, by rw [e_tick, e_sp]; exact wf.tickPrice,
    fun x => ?_, fun x hx => ?_, fun x => ?_, by rw [e_liq]; exact hact.2, fun t => ?_, ?_,
    hgross, fun t => ?_, fun t ht => ?_, fun t ht => ?_, fun i => by rw [e_g]; exact wf.globalNonneg i,
    fun x hx i => ?_⟩, fun hv => ?_⟩
  · -- live
    by_cases hx : x = k
    · subst hx; rw [hpk]; exact hlivek
    · rw [hmem x hx, hpos' x hx]; exact wf.live x
  · -- range
    by_cases hxk : x = k
    · subst hxk; exact hck
    · exact wf.range x ((hmem x hxk).mp hx)
  · -- liquidity bound
    by_cases hx : x = k
    · subst hx; rw [hpk]; exact hL'lt
    · rw [hpos' x hx]; exact wf.liquidityLt x
  · -- gross bound
    rw [e_ticks]
    by_cases hd : d = 0
    · rw [hzero hd t]; exact wf.grossLt t
    by_cases htl : t = lower k
    · subst htl; exact (hmov hd).1.lt
    by_cases htu : t = upper k
    · subst htu; exact (hmov hd).2.lt
    rw [hoth t htl htu]; exact wf.grossLt t
  · -- active
    rw [e_liq, e_tick, hshift, hact.1, wf.active]
    split_ifs <;> omega
  · -- net
    have hg := hgross t
    have hA : 0 ≤ s'.liqSum (fun x => lower x = t) :=
      Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
    have hB : 0 ≤ s'.liqSum (fun x => upper x = t) :=
      Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
    have sA := hshift (fun x => lower x = t) inferInstance
    have sB := hshift (fun x => upper x = t) inferInstance
    rw [hdL] at sA sB
    have hn0 := wf.net t
    rw [sA, sB] at hg
    rw [sA] at hA
    rw [sB] at hB
    rw [sA, sB]
    by_cases h0 : (s'.ticks t).gross = 0
    · have hcl : s'.ticks t = default := by
        rw [e_ticks] at h0 ⊢
        by_cases hd : d = 0
        · rw [hzero hd t] at h0 ⊢; exact wf.cleared t h0
        by_cases htl : t = lower k
        · subst htl; exact (hmov hd).1.cleared h0
        by_cases htu : t = upper k
        · subst htu; exact (hmov hd).2.cleared h0
        rw [hoth t htl htu] at h0 ⊢; exact wf.cleared t h0
      rw [hcl]
      rw [h0, Nat.cast_zero] at hg
      show (0 : Int) = _
      split_ifs at hg hA hB ⊢ <;> omega
    · rw [e_ticks] at h0 ⊢
      by_cases hd : d = 0
      · rw [hzero hd t]; split_ifs <;> omega
      by_cases htl : t = lower k
      · subst htl
        rw [(hmov hd).1.net h0, if_pos rfl, if_neg (ne_of_gt hlh)]; omega
      by_cases htu : t = upper k
      · subst htu
        rw [(hmov hd).2.net h0, if_neg (ne_of_lt hlh), if_pos rfl]; omega
      rw [hoth t htl htu, if_neg (Ne.symm htl), if_neg (Ne.symm htu)]; omega
  · -- cleared
    rw [e_ticks] at ht ⊢
    by_cases hd : d = 0
    · rw [hzero hd t] at ht ⊢; exact wf.cleared t ht
    by_cases htl : t = lower k
    · subst htl; exact (hmov hd).1.cleared ht
    by_cases htu : t = upper k
    · subst htu; exact (hmov hd).2.cleared ht
    rw [hoth t htl htu] at ht ⊢; exact wf.cleared t ht
  · -- aligned
    rw [e_spc]
    rw [e_ticks] at ht
    by_cases hd : d = 0
    · rw [hzero hd t] at ht; exact wf.aligned t ht
    by_cases htl : t = lower k
    · subst htl; exact (hmov hd).1.aligned ht
    by_cases htu : t = upper k
    · subst htu; exact (hmov hd).2.aligned ht
    rw [hoth t htl htu] at ht; exact wf.aligned t ht
  · -- snapshots
    by_cases hxk : x = k
    · subst hxk
      exact le_of_eq ((hown i).2.1 ((hlivek).mp hx)).symm
    · have hxs := (hmem x hxk).mp hx
      obtain ⟨hp1, -, hi1⟩ := hframe x hxs hxk
      rw [hp1, hi1]
      exact wf.snapshot x hxs i
  · exact ⟨by rw [e_fee.1]; exact hv.1, by rw [e_fee.1]; exact hv.2.1, by rw [e_fee.2]; exact hv.2.2⟩

end Blanc.CL.Model
