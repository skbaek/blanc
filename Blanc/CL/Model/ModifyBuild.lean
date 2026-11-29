import Blanc.CL.Model.ModifyFrame
import Blanc.CL.Model.Bitmap

/-!
# `modifyLiquidity` built from its steps, and the bitmap a tick update implies

The converse of `modifyLiquidity_spec` (`Blanc/CL/Model/ModifyFrame.lean`): a returning
`updateTick`, `updateTicks` and `modifyLiquidity` from the values of their steps
(`updateTick_of`, `updateTicks_of`, `modifyLiquidity_of`). A refinement proof computes each step
from the stored words and needs the model to return.

The bitmap the tick records imply (`Pool.bitmapWord`) depends only on which ticks carry gross
liquidity: it is unchanged when no tick changes between empty and nonempty
(`bitmapWord_of_iff`), and one aligned tick that does flips one bit of its word
(`bitmapWord_flip`).
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-! ### The steps -/

omit [PositionKey K] [DecidableEq K] in
/-- `updateTick` returns on a fitting gross and net liquidity. -/
theorem updateTick_of {s : Pool K} {t d : Int} {upper : Bool} {g : Nat}
    (hg : LiquidityMath.addDelta (s.ticks t).gross d = some g)
    (hn : InI 128 (if upper then (s.ticks t).net - d else (s.ticks t).net + d)) :
    updateTick s t d upper = some ({ s with ticks := Function.update s.ticks t (updatedTick s t d upper g) },
      decide (g = 0) != decide ((s.ticks t).gross = 0), g) := by
  unfold updateTick
  dsimp only
  rw [hg]
  unfold checkedI
  rw [ite_eq_left hn]
  rfl

/-- `updateTicks` returns on fitting liquidities, the cap kept on an addition and flipped ticks
aligned. -/
theorem updateTicks_of {s : Pool K} {lo hi d : Int} (hlh : lo ≠ hi) {gL gU : Nat}
    (hgL : LiquidityMath.addDelta (s.ticks lo).gross d = some gL) (hnL : InI 128 ((s.ticks lo).net + d))
    (hgU : LiquidityMath.addDelta (s.ticks hi).gross d = some gU) (hnU : InI 128 ((s.ticks hi).net - d))
    (cap : ¬ (0 ≤ d ∧ (maxLiquidityPerTick s.tickSpacing < gL ∨ maxLiquidityPerTick s.tickSpacing < gU)))
    (aligned : ¬ (((decide (gL = 0) != decide ((s.ticks lo).gross = 0)) = true ∧ lo % s.tickSpacing ≠ 0) ∨
      ((decide (gU = 0) != decide ((s.ticks hi).gross = 0)) = true ∧ hi % s.tickSpacing ≠ 0))) :
    updateTicks s lo hi d = some ({ s with
        ticks := Function.update (Function.update s.ticks lo (updatedTick s lo d false gL)) hi
          (updatedTick s hi d true gU) },
      decide (gL = 0) != decide ((s.ticks lo).gross = 0), decide (gU = 0) != decide ((s.ticks hi).gross = 0)) := by
  have hhi : (Function.update s.ticks lo (updatedTick s lo d false gL)) hi = s.ticks hi :=
    Function.update_of_ne (Ne.symm hlh) _ _
  unfold updateTicks
  rw [updateTick_of hgL (by simpa only [Bool.false_eq_true, ite_false] using hnL)]
  dsimp only
  rw [updateTick_of (s := { s with ticks := Function.update s.ticks lo (updatedTick s lo d false gL) })
    (by dsimp only; rw [hhi]; exact hgU) (by dsimp only; rw [hhi]; simpa only [ite_true] using hnU)]
  dsimp only
  simp only [hhi, updatedTick_update hlh]
  rw [ite_eq_right cap, ite_eq_right aligned]

/-- **`modifyLiquidity` built from its steps**: the converse of `modifyLiquidity_spec`. -/
theorem modifyLiquidity_of {s : Pool K} {k : K} {d : Int} (fits : InI 128 d)
    (ck : checkTicks (lower k) (upper k)) {s1 : Pool K} {flL flU : Bool}
    (hT : (if d ≠ 0 then updateTicks s (lower k) (upper k) d else some (s, false, false)) = some (s1, flL, flU))
    {L' fees0 fees1 : Nat}
    (hP : positionUpdate (s1.pos k).liquidity d (wrapU 256 (s1.insideU 0 (lower k) (upper k)))
        (wrapU 256 (s1.insideU 1 (lower k) (upper k))) (wrapU 256 (s1.pos k).last0)
        (wrapU 256 (s1.pos k).last1) = some (L', fees0, fees1))
    {fa : Int × Int} (hF : feeDelta fees0 fees1 = some fa) {δ : Int × Int} {act : Nat}
    (zero : d = 0 → δ = (0, 0) ∧ act = s1.liquidity)
    (nonzero : d ≠ 0 → modifyLiquidityDelta s1.tick (lower k) (upper k) s1.sqrtPrice d = some δ ∧
      modifyLiquidityActive s1.tick (lower k) (upper k) s1.liquidity d = some act)
    {c0 c1 : Int} (hD : addDelta128 δ fa = some (c0, c1)) :
    modifyLiquidity s k d = some ({ s1 with
        pos := Function.update s1.pos k
          ⟨L', s1.insideU 0 (lower k) (upper k), s1.insideU 1 (lower k) (upper k)⟩,
        live := if 0 < L' then insert k s1.live else s1.live.erase k,
        ticks := clearedTicks d flL flU (lower k) (upper k) s1.ticks,
        liquidity := act }, ⟨-c0, -c1, 0, 0⟩) := by
  unfold modifyLiquidity
  simp only [clears_all]
  rw [ite_eq_right (by tauto)]
  rw [hT]
  dsimp only
  rw [hP]
  dsimp only
  rw [hF]
  dsimp only
  by_cases hd : d = 0
  · obtain ⟨rfl, rfl⟩ := zero hd
    rw [ite_eq_left hd]
    try dsimp only
    rw [hD]
  · obtain ⟨hM, hA⟩ := nonzero hd
    rw [ite_eq_right hd]
    rw [hM, hA]
    try dsimp only
    rw [hD]

/-! ### The bitmap -/

variable {K : Type} [PositionKey K]

/-- A bitmap word agrees with a number below `2^256` whose bit `j` is `f j` for `j < 256`. -/
private theorem bitmapWord_eq_of_bits (s : Pool K) (w : Int) {n : Nat} (hn : n < 2 ^ 256)
    (bits : ∀ j < 256, n.testBit j = decide (0 < (s.ticks ((w * 256 + (j : Int)) * s.tickSpacing)).gross)) :
    s.bitmapWord w = n := by
  obtain ⟨lt, spec⟩ := bitmapWord_spec s w
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 256
  · rw [spec j hj, bits j hj]
  · rw [Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- **The bitmap is unchanged** when no tick changes between empty and nonempty. -/
theorem bitmapWord_of_iff {s s' : Pool K} (hsp : s'.tickSpacing = s.tickSpacing)
    (same : ∀ t, 0 < (s'.ticks t).gross ↔ 0 < (s.ticks t).gross) : s'.bitmapWord = s.bitmapWord := by
  funext w
  refine bitmapWord_eq_of_bits s' w (bitmapWord_spec s w).1 fun j hj => ?_
  rw [(bitmapWord_spec s w).2 j hj, hsp, decide_eq_decide.mpr (same _).symm]

/-- **One aligned tick flips one bit**: when only the tick `(256·w₀ + b₀)·spacing` changes
between empty and nonempty, the bitmap word `w₀` flips bit `b₀` and every other word stays. -/
theorem bitmapWord_flip {s s' : Pool K} (hsp : s'.tickSpacing = s.tickSpacing) (pos : 0 < s.tickSpacing)
    {w0 : Int} {b0 : Nat} (hb : b0 < 256)
    (same : ∀ t, t ≠ (w0 * 256 + b0) * s.tickSpacing → (0 < (s'.ticks t).gross ↔ 0 < (s.ticks t).gross))
    (flip : 0 < (s'.ticks ((w0 * 256 + b0) * s.tickSpacing)).gross ↔
      ¬ 0 < (s.ticks ((w0 * 256 + b0) * s.tickSpacing)).gross) (w : Int) :
    s'.bitmapWord w = if w = w0 then s.bitmapWord w ^^^ 2 ^ b0 else s.bitmapWord w := by
  obtain ⟨lt, spec⟩ := bitmapWord_spec s w
  have ne_of {j : Nat} (hj : j < 256) (h : ¬ (w = w0 ∧ j = b0)) :
      (w * 256 + (j : Int)) * s.tickSpacing ≠ (w0 * 256 + b0) * s.tickSpacing := fun e => by
    have := Int.eq_of_mul_eq_mul_right (Int.ne_of_gt pos) e
    apply h
    omega
  split
  · rename_i hw
    subst hw
    have xlt : s.bitmapWord w ^^^ 2 ^ b0 < 2 ^ 256 :=
      Nat.xor_lt_two_pow lt (Nat.pow_lt_pow_right (by decide) hb)
    refine bitmapWord_eq_of_bits s' w xlt fun j hj => ?_
    rw [Nat.testBit_xor, spec j hj, Nat.testBit_two_pow, hsp]
    by_cases hj0 : j = b0
    · subst hj0
      rw [decide_eq_true rfl]
      by_cases g : 0 < (s.ticks ((w * 256 + (j : Int)) * s.tickSpacing)).gross
      · rw [decide_eq_true g, decide_eq_false (fun h => flip.mp h g)]; rfl
      · rw [decide_eq_false g, decide_eq_true (flip.mpr g)]; rfl
    · rw [decide_eq_false (Ne.symm hj0), Bool.xor_false,
        decide_eq_decide.mpr (same _ (ne_of hj (fun h => hj0 h.2))).symm]
  · rename_i hw
    refine bitmapWord_eq_of_bits s' w lt fun j hj => ?_
    rw [spec j hj, hsp, decide_eq_decide.mpr (same _ (ne_of hj (fun h => hw h.1))).symm]

/-! ### Widths and clears -/

/-- The principal amounts `modifyLiquidityDelta` returns are `int128`s. -/
theorem modifyLiquidityDelta_inI {tick lo hi : Int} {sqrtP : Nat} {d x y : Int}
    (h : Blanc.CL.modifyLiquidityDelta tick lo hi sqrtP d = some (x, y)) : Blanc.CL.InI 128 x ∧ Blanc.CL.InI 128 y := by
  have z : Blanc.CL.InI 128 0 := by unfold Blanc.CL.InI; norm_num only [and_self]
  have cast {o : Option Int} {v : Int} (e : o.bind toInt128 = some v) : Blanc.CL.InI 128 v := by
    obtain ⟨a, -, ha⟩ := Option.bind_eq_some_iff.mp e
    unfold toInt128 at ha
    split at ha
    · cases ha; assumption
    · cases ha
  unfold Blanc.CL.modifyLiquidityDelta at h
  split at h
  · cases h
  split at h
  · cases h; exact ⟨z, z⟩
  split at h
  · split at h
    · generalize hA : (getAmount0DeltaSigned _ _ d).bind toInt128 = A at h
      cases A <;> cases h
      exact ⟨cast hA, z⟩
    split at h
    · generalize hA : (getAmount0DeltaSigned _ _ d).bind toInt128 = A at h
      generalize hB : (getAmount1DeltaSigned _ _ d).bind toInt128 = B at h
      cases A <;> cases B <;> cases h
      exact ⟨cast hA, cast hB⟩
    · generalize hB : (getAmount1DeltaSigned _ _ d).bind toInt128 = B at h
      cases B <;> cases h
      exact ⟨z, cast hB⟩
  · cases h

/-- On a removal, a flipped tick is left without gross liquidity. -/
theorem updateTicks_cleared [DecidableEq K] {s s1 : Pool K} {lo hi d : Int} {flL flU : Bool} (hlh : lo ≠ hi)
    (h : updateTicks s lo hi d = some (s1, flL, flU)) (neg : d < 0) :
    (flL = true → (s1.ticks lo).gross = 0) ∧ (flU = true → (s1.ticks hi).gross = 0) := by
  obtain ⟨gL, gU, rfl, hgL, hgU, -, -, -, -, hfL, hfU, -, -⟩ := updateTicks_eq hlh h
  have lo' : (Function.update (Function.update s.ticks lo (updatedTick s lo d false gL)) hi
      (updatedTick s hi d true gU) lo).gross = gL := by
    rw [Function.update_of_ne hlh, Function.update_self]; rfl
  have hi' : (Function.update (Function.update s.ticks lo (updatedTick s lo d false gL)) hi
      (updatedTick s hi d true gU) hi).gross = gU := by
    rw [Function.update_self]; rfl
  refine ⟨fun f => ?_, fun f => ?_⟩
  · show (Function.update (Function.update s.ticks lo (updatedTick s lo d false gL)) hi
      (updatedTick s hi d true gU) lo).gross = 0
    rw [lo']
    rw [hfL] at f
    by_cases a : gL = 0
    · exact a
    · by_cases b : (s.ticks lo).gross = 0
      · omega
      · simp only [a, b, decide_false, bne_self_eq_false, Bool.false_eq_true] at f
  · show (Function.update (Function.update s.ticks lo (updatedTick s lo d false gL)) hi
      (updatedTick s hi d true gU) hi).gross = 0
    rw [hi']
    rw [hfU] at f
    by_cases a : gU = 0
    · exact a
    · by_cases b : (s.ticks hi).gross = 0
      · omega
      · simp only [a, b, decide_false, bne_self_eq_false, Bool.false_eq_true] at f

end Blanc.CL.Model
