import Blanc.CL.Model.FeeLaws


/-!
# What a swap step takes from the amount remaining

For the no-wrap side conditions of a whole swap: an exact-input step never takes more than the
amount remaining (`amountIn + feeAmount ≤ |remaining|`), and an exact-output step never pays out
more than the amount remaining (`amountOut ≤ remaining`). Both are laws of v4's
`computeSwapStep`; v3's step meets them too.
-/

namespace Blanc.CL.SwapMath

open Jaune SqrtPriceMath

private theorem subW_maxSwapFee' {f : Nat} (hf : f ≤ maxSwapFee) :
    subW maxSwapFee f = maxSwapFee - f :=
  subW_of_le hf (by unfold maxSwapFee; omega)

/-- **An exact-input step takes at most the amount remaining.** -/
theorem computeSwapStep_exactIn_le {p target L : Nat} {a : Int} {fee : Nat} {r : StepResult}
    (hf : fee ≤ maxSwapFee) (ha : a < 0) (h : computeSwapStep p target L a fee = some r) :
    r.amountIn + r.feeAmount ≤ wrapU 256 (-a) := by
  unfold computeSwapStep at h
  generalize decide (target ≤ p) = zf at h
  dsimp only at h
  rw [if_pos ha] at h
  have hrem := wrapU_lt 256 (-a)
  generalize wrapU 256 (-a) = rem at h hrem ⊢
  cases hM : FullMath.mulDiv rem (subW maxSwapFee fee) maxSwapFee with
  | none => rw [hM] at h; exact absurd h nofun
  | some lessFee =>
    rw [hM] at h
    dsimp only at h
    have hlf := FullMath.mulDiv_eq_some hM
    rw [subW_maxSwapFee' hf] at hlf
    have hle : lessFee ≤ rem := by
      rw [hlf]
      calc rem * (maxSwapFee - fee) / maxSwapFee ≤ rem * maxSwapFee / maxSwapFee :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
        _ = rem := Nat.mul_div_cancel _ (by unfold maxSwapFee; omega)
    have h1 : lessFee * maxSwapFee ≤ rem * (maxSwapFee - fee) := by
      rw [hlf]; exact Nat.div_mul_le_self _ _
    cases hT : (if zf = true then getAmount0Delta target p L true
        else getAmount1Delta p target L true) with
    | none => rw [hT] at h; exact absurd h nofun
    | some A =>
      rw [hT] at h
      dsimp only at h
      have tail : ∀ (n i g : Nat), i + g ≤ rem →
          (Option.map (fun amountOut ↦ (⟨n, i, amountOut, g⟩ : StepResult))
            (if zf = true then getAmount1Delta n p L false
              else getAmount0Delta p n L false) = some r) →
          r.amountIn + r.feeAmount ≤ rem := by
        intro n i g hg hr
        cases hO : (if zf = true then getAmount1Delta n p L false
            else getAmount0Delta p n L false) with
        | none => rw [hO] at hr; exact absurd hr nofun
        | some o =>
          rw [hO, Option.map_some, Option.some.injEq] at hr
          subst hr
          exact hg
      by_cases hA : A ≤ lessFee
      · rw [if_pos hA] at h
        by_cases hmax : fee = maxSwapFee
        · rw [if_pos hmax] at h
          have h0 : lessFee = 0 := by
            rw [hlf, hmax, Nat.sub_self, Nat.mul_zero, Nat.zero_div]
          refine tail target A A ?_ h
          omega
        · rw [if_neg hmax] at h
          cases hF : FullMath.mulDivRoundingUp A fee (subW maxSwapFee fee) with
          | none => rw [hF] at h; exact absurd h nofun
          | some g =>
            rw [hF, Option.map_some] at h
            refine tail target A g ?_ h
            have hb := (FullMath.mulDivRoundingUp_bounds hF).2
            rw [subW_maxSwapFee' hf] at hb
            have hD : 0 < maxSwapFee - fee := by omega
            have e : A * (maxSwapFee - fee) + A * fee = A * maxSwapFee := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hf]
            have h2 : A * maxSwapFee ≤ lessFee * maxSwapFee := Nat.mul_le_mul_right _ hA
            have h3 : (A + g) * (maxSwapFee - fee) < (rem + 1) * (maxSwapFee - fee) := by
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
              omega
            have := Nat.lt_of_mul_lt_mul_right h3
            omega
      · rw [if_neg hA] at h
        cases hG : getNextSqrtPriceFromInput p L lessFee zf with
        | none => rw [hG] at h; exact absurd h nofun
        | some n =>
          rw [hG, Option.map_some] at h
          refine tail n lessFee (subW rem lessFee) ?_ h
          rw [subW_of_le hle hrem]
          omega

/-- **An exact-output step pays out at most the amount remaining.** -/
theorem computeSwapStep_exactOut_le {p target L : Nat} {a : Int} {fee : Nat} {r : StepResult}
    (ha : 0 ≤ a) (h : computeSwapStep p target L a fee = some r) :
    r.amountOut ≤ a.toNat := by
  unfold computeSwapStep at h
  generalize decide (target ≤ p) = zf at h
  dsimp only at h
  rw [if_neg (by omega)] at h
  generalize a.toNat = rem at h ⊢
  cases hT : (if zf = true then getAmount1Delta target p L false
      else getAmount0Delta p target L false) with
  | none => rw [hT] at h; exact absurd h nofun
  | some outT =>
    rw [hT] at h
    dsimp only at h
    have tail : ∀ (n o : Nat), o ≤ rem →
        (match (if zf = true then getAmount0Delta n p L true else getAmount1Delta p n L true) with
          | none => none
          | some amountIn =>
            (FullMath.mulDivRoundingUp amountIn fee (subW maxSwapFee fee)).map
              fun fee => (⟨n, amountIn, o, fee⟩ : StepResult)) = some r →
        r.amountOut ≤ rem := by
      intro n o ho hr
      cases hI : (if zf = true then getAmount0Delta n p L true else getAmount1Delta p n L true) with
      | none => rw [hI] at hr; exact absurd hr nofun
      | some i =>
        rw [hI] at hr
        dsimp only at hr
        cases hF : FullMath.mulDivRoundingUp i fee (subW maxSwapFee fee) with
        | none => rw [hF] at hr; exact absurd hr nofun
        | some g =>
          rw [hF, Option.map_some, Option.some.injEq] at hr
          subst hr
          exact ho
    by_cases hr : rem ≥ outT
    · rw [if_pos hr] at h
      exact tail target outT hr h
    · rw [if_neg hr] at h
      cases hG : getNextSqrtPriceFromOutput p L rem zf with
      | none => rw [hG] at h; exact absurd h nofun
      | some n =>
        rw [hG, Option.map_some] at h
        exact tail n rem (le_refl _) h

end Blanc.CL.SwapMath
