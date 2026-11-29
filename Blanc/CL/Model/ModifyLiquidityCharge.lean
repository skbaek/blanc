import Blanc.CL.Model.ModifyLiquidityLaw

/-!
# The exact charge of `modifyLiquidity`

`modifyLiquidity_own` states the fees a changed position is paid only as at most its exact fees.
`modifyLiquidity_charge` states them exactly, as the contract reads them before the change: the
charge on each side is the negation of `principalSigned` plus `feesOwed` of the wrapped growth
inside the range and the wrapped snapshot, at the position's liquidity before. The fees the model
pays are read after the ticks update (`Position.update`); a position with liquidity keeps both its
ticks initialised, so the update leaves the growth inside its range as it was (`ticked_own`), and
a position without liquidity is owed nothing either way. `positionUpdate_fees_before` states the
same of the fees `Position.update` pays after the ticks update.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-- **The exact charge of `modifyLiquidity`**: on each side, the negation of `principalSigned` at the
price and tick before plus the fees owed at the growth inside and the snapshot before, both wrapped,
at the liquidity before. -/
theorem modifyLiquidity_charge {s s' : Pool K} {k : K} {d : Int} {c : Charge} (wf : WellFormed s)
    (h : modifyLiquidity s k d = some (s', c)) (i : Fin 2) :
    c.amount i = -(principalSigned i d (lower k) (upper k) s.sqrtPrice s.tick +
      (feesOwed (wrapU 256 (s.insideU i (lower k) (upper k))) (wrapU 256 ((s.pos k).last i))
        (s.pos k).liquidity : Int)) := by
  obtain ⟨hd128, hck, s1, flL, flU, L', fees0, fees1, fa, δ, act, c0, c1, hT, hP, hF, hδ0, hδ,
    hD, rfl, rfl⟩ := modifyLiquidity_spec h
  clear h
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
    · rw [ite_eq_left hd0] at hP
      by_cases hL0 : (s1.pos k).liquidity = 0
      · rw [ite_eq_left hL0] at hP; exact absurd hP nofun
      · rw [ite_eq_right hL0, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at hP
        obtain ⟨rfl, rfl, rfl⟩ := hP
        exact ⟨by omega, rfl, rfl⟩
    · rw [ite_eq_right hd0] at hP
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
      · rw [ite_eq_right (not_not.mpr hd0), Option.some.injEq, Prod.mk.injEq] at hT
        rw [← hT.1]
      · rw [ite_eq_left hd0] at hT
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
      · rw [ite_eq_left hi, e0, hi]
      · rw [ite_eq_right hi, e1]
        have : i = 1 := by omega
        rw [this]
  clear hδ hδ0 hT
  -- the fee delta and the sum
  have hfa : fa = ((fees0 : Int), (fees1 : Int)) := by
    unfold feeDelta toInt128U at hF
    by_cases a : fees0 < 2 ^ 127
    · by_cases b : fees1 < 2 ^ 127
      · rw [ite_eq_left a, ite_eq_left b, Option.some.injEq] at hF; exact hF.symm
      · rw [ite_eq_left a, ite_eq_right b] at hF; exact absurd hF nofun
    · rw [ite_eq_right a] at hF; exact absurd hF nofun
  have hc : c0 = δ.1 + fees0 ∧ c1 = δ.2 + fees1 := by
    unfold addDelta128 toInt128 at hD
    rw [hfa] at hD
    dsimp only at hD
    by_cases a : InI 128 (δ.1 + fees0)
    · by_cases b : InI 128 (δ.2 + fees1)
      · rw [ite_eq_left a, ite_eq_left b, Option.some.injEq, Prod.mk.injEq] at hD
        exact ⟨hD.1.symm, hD.2.symm⟩
      · rw [ite_eq_left a, ite_eq_right b] at hD; exact absurd hD nofun
    · rw [ite_eq_right a] at hD; exact absurd hD nofun
  clear hD hF hfa
  have fees : (if i = 0 then fees0 else fees1) = feesOwed (wrapU 256 (s.insideU i (lower k) (upper k)))
      (wrapU 256 ((s.pos k).last i)) (s.pos k).liquidity := by
    by_cases hL : (s.pos k).liquidity = 0
    · rw [hf0, hf1, hL, feesOwed_zero_liquidity, feesOwed_zero_liquidity, feesOwed_zero_liquidity, ite_self]
    · have hL0 : 0 < (s.pos k).liquidity := Nat.pos_of_ne_zero hL
      rw [hf0, hf1, hbefore hL0 0, hbefore hL0 1]
      unfold Position.last
      by_cases hi : i = 0
      · subst hi; rfl
      · have : i = 1 := by omega
        subst this; rfl
  rw [← hδi i, ← fees]
  unfold Charge.amount
  dsimp only
  by_cases hi : i = 0
  · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, hc.1]
  · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, hc.2]

/-- The fees `Position.update` pays are `feesOwed` at the growths and snapshots it is given, at the
liquidity before. -/
theorem positionUpdate_fees {L : Nat} {d : Int} {in0 in1 l0 l1 L' f0 f1 : Nat}
    (h : positionUpdate L d in0 in1 l0 l1 = some (L', f0, f1)) :
    f0 = feesOwed in0 l0 L ∧ f1 = feesOwed in1 l1 L := by
  unfold positionUpdate at h
  dsimp only at h
  split at h
  · split at h
    · cases h
    · cases h
      exact ⟨rfl, rfl⟩
  · cases hA : LiquidityMath.addDelta L d with
    | none => rw [hA] at h; cases h
    | some z =>
      rw [hA, Option.map_some, Option.some.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
      exact ⟨h.2.1.symm, h.2.2.symm⟩

/-- **The fees a liquidity change pays, read before its ticks update**: when the model's
`modifyLiquidity` runs, the fees `Position.update` pays after the ticks update are those owed at
the growth inside and the snapshot before. -/
theorem positionUpdate_fees_before {s s' s1 : Pool K} {k : K} {d : Int} {c : Charge} {flL flU : Bool}
    (wf : WellFormed s) (h : modifyLiquidity s k d = some (s', c))
    (hT : (if d ≠ 0 then updateTicks s (lower k) (upper k) d else some (s, false, false)) = some (s1, flL, flU))
    {L' f0 f1 : Nat}
    (hP : positionUpdate (s1.pos k).liquidity d (wrapU 256 (s1.insideU 0 (lower k) (upper k)))
        (wrapU 256 (s1.insideU 1 (lower k) (upper k))) (wrapU 256 (s1.pos k).last0)
        (wrapU 256 (s1.pos k).last1) = some (L', f0, f1)) (i : Fin 2) :
    (if i = 0 then f0 else f1) = feesOwed (wrapU 256 (s.insideU i (lower k) (upper k)))
      (wrapU 256 ((s.pos k).last i)) (s.pos k).liquidity := by
  obtain ⟨hck, L2, hL2, -, -, -, -, -⟩ := modifyLiquidity_own wf h
  have hlh : lower k ≠ upper k := by have := hck.1; omega
  have hLd : 0 ≤ ((s.pos k).liquidity : Int) + d := by omega
  obtain ⟨-, -, -, -, hpos, -, -, hin, -⟩ := ticked_own wf hlh hLd hT
  obtain ⟨e0, e1⟩ := positionUpdate_fees hP
  rw [hpos] at e0 e1
  unfold Position.last
  by_cases hL : (s.pos k).liquidity = 0
  · rw [e0, e1, hL, feesOwed_zero_liquidity, feesOwed_zero_liquidity, feesOwed_zero_liquidity, ite_self]
  · have pos := Nat.pos_of_ne_zero hL
    rw [hin pos 0] at e0
    rw [hin pos 1] at e1
    by_cases hi : i = 0
    · rw [ite_eq_left hi, ite_eq_left hi, e0, hi]
    · rw [ite_eq_right hi, ite_eq_right hi, e1]
      have : i = 1 := by omega
      rw [this]

end Blanc.CL.Model
