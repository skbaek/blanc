import Blanc.CL.Model.NextPrice

/-!
# The laws of v4's swap step that the solvency argument uses (goal row C1, appendix E8)

For `SwapMath.computeSwapStep p target L amountRemaining feePips` returning `r`, with prices
positive and below `2^160` and `L` a `uint128`, in integer cross-multiplied form
(`N = L·2^96`, `n = r.sqrtPriceNext`):

* **the price moves toward the target and not past it**;
* **the input charged covers the exact rise in principal** on the input side:
  leftward (`target ≤ p`, token 0 in) `N·(p − n) ≤ amountIn·(p·n)`;
  rightward (token 1 in) `L·(n − p) ≤ amountIn·2^96`;
* **the output paid is at most the exact fall** on the output side:
  leftward `amountOut·2^96 ≤ L·(p − n)`; rightward `amountOut·(n·p) ≤ N·(n − p)`.

The fee is not constrained here: the step charges `amountIn + feeAmount`, and the argument
credits the fee to the positions and the protocol separately (`Blanc.CL.Model.FeeLaws`).
These are laws both versions meet: v3's step (E8) differs only in how an unreached exact-input
budget is split between `amountIn` and the fee, and both splits keep `amountIn` at least the
exact amount the price moved by.
-/

namespace Blanc.CL.SwapMath


open Jaune SqrtPriceMath

/-- `x < ⌈⌈X/B⌉/A⌉` gives `x·(B·A) < X`. -/
theorem lt_of_lt_ceilDiv_ceilDiv {x X A B : Nat} (hA : A ≠ 0) (hB : B ≠ 0)
    (h : x < ceilDiv (ceilDiv X B) A) : x * (B * A) < X := by
  by_contra hc
  have h1 : ceilDiv X B ≤ x * A := (ceilDiv_le_iff hB _ _).mpr (by
    rw [Nat.mul_assoc, Nat.mul_comm A B]; omega)
  have h2 : ceilDiv (ceilDiv X B) A ≤ x := (ceilDiv_le_iff hA _ _).mpr h1
  omega

/-- `x < ⌈X/D⌉` gives `x·D < X`. -/
theorem lt_of_lt_ceilDiv {x X D : Nat} (hD : D ≠ 0) (h : x < ceilDiv X D) : x * D < X := by
  by_contra hc
  have := (ceilDiv_le_iff hD X x).mpr (by omega)
  omega

/-- `x < ⌊X/D⌋` gives `x·D < X`. -/
theorem lt_of_lt_div {x X D : Nat} (hD : 0 < D) (h : x < X / D) : x * D < X := by
  have := Nat.div_mul_le_self X D
  have : x * D < X / D * D := Nat.mul_lt_mul_of_pos_right h hD
  omega

/-- **Leftward step laws** (`target ≤ p`: token 0 in, token 1 out). -/
theorem computeSwapStep_laws_left {p target L : Nat} {a : Int} {fee : Nat} {r : StepResult}
    (hp160 : p < 2 ^ 160) (ht : 0 < target) (htp : target ≤ p) (hL : L < 2 ^ 128)
    (h : computeSwapStep p target L a fee = some r) :
    target ≤ r.sqrtPriceNext ∧ r.sqrtPriceNext ≤ p ∧
      L * 2 ^ 96 * (p - r.sqrtPriceNext) ≤ r.amountIn * (p * r.sqrtPriceNext) ∧
      r.amountOut * 2 ^ 96 ≤ L * (p - r.sqrtPriceNext) := by
  have hmin : min target p = target := Nat.min_eq_left htp
  have hmax : max target p = p := Nat.max_eq_right htp
  have hin0 := getAmount0Delta_up_eq (a := target) (b := p) hL (by omega)
  have hout1 := getAmount1Delta_down_eq (a := target) (b := p) hL (by omega) hp160
  rw [hmin, hmax] at hin0 hout1
  unfold computeSwapStep at h
  simp only [htp, decide_true, ite_true] at h
  split at h
  · -- exact input
    generalize FullMath.mulDiv (wrapU 256 (-a)) (subW maxSwapFee fee) maxSwapFee = M at h
    cases M with
    | none => simp only [Option.map_none, reduceCtorEq] at h
    | some lessFee =>
      generalize hT : getAmount0Delta target p L true = T at h
      cases T with
      | none => simp only [Option.map_none, reduceCtorEq] at h
      | some A =>
        have hAc : L * 2 ^ 96 * (p - target) ≤ A * (p * target) := by
          rw [hin0, Option.some.injEq] at hT; rw [← hT]
          exact le_amount0Ceil_mul (by omega) (by omega)
        simp only at h
        by_cases hle : A ≤ lessFee
        · -- the target is reached
          simp only [hle, ite_true] at h
          have fin : ∀ f' : Nat, (Option.map
                (fun amountOut ↦ (⟨target, A, amountOut, f'⟩ : StepResult))
                (getAmount1Delta target p L false) = some r) →
              target ≤ r.sqrtPriceNext ∧ r.sqrtPriceNext ≤ p ∧
              L * 2 ^ 96 * (p - r.sqrtPriceNext) ≤ r.amountIn * (p * r.sqrtPriceNext) ∧
              r.amountOut * 2 ^ 96 ≤ L * (p - r.sqrtPriceNext) := by
            intro f' hr
            generalize hO : getAmount1Delta target p L false = O at hr
            cases O with
            | none => simp only [Option.map_none, reduceCtorEq] at hr
            | some out =>
              simp only [Option.map_some, Option.some.injEq] at hr
              subst hr
              rw [hout1, Option.some.injEq] at hO
              refine ⟨le_refl _, htp, hAc, ?_⟩
              simp only
              rw [← hO]; exact amount1Floor_mul_le _ _ _
          by_cases hf : fee = maxSwapFee
          · simp only [hf, ite_true] at h
            exact fin _ h
          · simp only [hf, ite_false] at h
            generalize FullMath.mulDivRoundingUp A fee (subW maxSwapFee fee) = F at h
            cases F with
            | none => simp only [Option.map_none, reduceCtorEq] at h
            | some g =>
              simp only [Option.map_some] at h
              exact fin _ h
        · -- the budget is exhausted before the target
          simp only [hle, ite_false] at h
          generalize hG : getNextSqrtPriceFromInput p L lessFee true = G at h
          cases G with
          | none => simp only [Option.map_none, reduceCtorEq] at h
          | some n =>
            simp only [Option.map_some] at h
            generalize hO : getAmount1Delta n p L false = O at h
            cases O with
            | none => simp only [Option.map_none, reduceCtorEq] at h
            | some out =>
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              simp only
              unfold getNextSqrtPriceFromInput at hG
              by_cases hpl : p = 0 ∨ L = 0
              · simp only [hpl, ite_true] at hG; simp only [Option.map_none, reduceCtorEq] at hG
              simp only [hpl, ite_false, ite_true] at hG
              have hp : 0 < p := by omega
              have hLp : 0 < L := by omega
              obtain ⟨hnp, hb⟩ := next0_add_bounds hp hp160 hL hG
              have hlt' : lessFee * (p * target) < L * 2 ^ 96 * (p - target) := by
                rw [hin0, Option.some.injEq] at hT
                exact lt_of_lt_ceilDiv_ceilDiv (by omega) (by omega)
                  (by rw [← amount0Ceil, hT]; omega)
              have htn : target ≤ n := by
                by_contra hc
                have h1 : n * (L * 2 ^ 96 + lessFee * p) + (L * 2 ^ 96 + lessFee * p)
                    ≤ target * (L * 2 ^ 96 + lessFee * p) := by
                  have := Nat.mul_le_mul_right (L * 2 ^ 96 + lessFee * p)
                    (show n + 1 ≤ target by omega)
                  linarith [Nat.add_mul n 1 (L * 2 ^ 96 + lessFee * p)]
                generalize L * 2 ^ 96 = N at hlt' h1 hb
                zify [htp] at hlt' h1 hb
                have e1 : (0 : Int) ≤ N := Int.natCast_nonneg N
                have e2 : (0 : Int) ≤ (lessFee : Int) * p := by positivity
                ring_nf at hlt' h1 hb e2
                linarith
              have hout := getAmount1Delta_down_eq (a := n) (b := p) hL (by omega) hp160
              rw [Nat.min_eq_left hnp, Nat.max_eq_right hnp, hO, Option.some.injEq] at hout
              refine ⟨htn, hnp, ?_, by rw [hout]; exact amount1Floor_mul_le _ _ _⟩
              generalize L * 2 ^ 96 = N at hb ⊢
              zify [hnp] at hb ⊢
              ring_nf at hb ⊢
              linarith
  · -- exact output
    generalize a.toNat = rem at h
    generalize hT : getAmount1Delta target p L false = T at h
    cases T with
    | none => simp only [Option.map_none, reduceCtorEq] at h
    | some outT =>
      rw [hout1, Option.some.injEq] at hT
      simp only at h
      -- the tail: the input for the price reached, then the fee
      have fin : ∀ n o : Nat, target ≤ n → n ≤ p → o * 2 ^ 96 ≤ L * (p - n) →
          ((match getAmount0Delta n p L true with
            | none => none
            | some amountIn =>
              Option.map (fun f ↦ (⟨n, amountIn, o, f⟩ : StepResult))
                (FullMath.mulDivRoundingUp amountIn fee (subW maxSwapFee fee)) :
              Option StepResult) = some r) →
          target ≤ r.sqrtPriceNext ∧ r.sqrtPriceNext ≤ p ∧
            L * 2 ^ 96 * (p - r.sqrtPriceNext) ≤ r.amountIn * (p * r.sqrtPriceNext) ∧
            r.amountOut * 2 ^ 96 ≤ L * (p - r.sqrtPriceNext) := by
        intro n o htn hnp ho hr
        have hI0 := getAmount0Delta_up_eq (a := n) (b := p) hL (by omega)
        rw [Nat.min_eq_left hnp, Nat.max_eq_right hnp] at hI0
        generalize hI : getAmount0Delta n p L true = I at hr
        cases I with
        | none => simp only [Option.map_none, reduceCtorEq] at hr
        | some amountIn =>
          rw [hI0, Option.some.injEq] at hI
          simp only at hr
          generalize FullMath.mulDivRoundingUp amountIn fee (subW maxSwapFee fee) = F at hr
          cases F with
          | none => simp only [Option.map_none, reduceCtorEq] at hr
          | some g =>
            simp only [Option.map_some, Option.some.injEq] at hr
            subst hr
            refine ⟨htn, hnp, ?_, ho⟩
            simp only
            rw [← hI]; exact le_amount0Ceil_mul (by omega) (by omega)
      by_cases hge : rem ≥ outT
      · simp only [hge, ite_true] at h
        exact fin target outT (le_refl _) htp (by rw [← hT]; exact amount1Floor_mul_le _ _ _) h
      · simp only [hge, ite_false] at h
        generalize hG : getNextSqrtPriceFromOutput p L rem true = G at h
        cases G with
        | none => simp only [Option.map_none, reduceCtorEq] at h
        | some n =>
          simp only [Option.map_some] at h
          unfold getNextSqrtPriceFromOutput at hG
          by_cases hpl : p = 0 ∨ L = 0
          · simp only [hpl, ite_true] at hG; simp only [Option.map_none, reduceCtorEq] at hG
          simp only [hpl, ite_false, ite_true] at hG
          have hLp : 0 < L := by omega
          obtain ⟨hnp, hb1, hb2⟩ := next1_sub_bounds hLp hG
          have hlt : rem * 2 ^ 96 < L * (p - target) :=
            lt_of_lt_div (Nat.two_pow_pos 96) (by rw [← amount1Floor, hT]; omega)
          have htn : target ≤ n := by
            by_contra hc
            have : (p - target + 1) * L ≤ (p - n) * L := Nat.mul_le_mul_right _ (by omega)
            have e : (p - target + 1) * L = L * (p - target) + L := by ring
            omega
          exact fin n rem htn hnp (by rw [Nat.mul_comm L]; exact hb1) h

/-- **Rightward step laws** (`p < target`: token 1 in, token 0 out). -/
theorem computeSwapStep_laws_right {p target L : Nat} {a : Int} {fee : Nat} {r : StepResult}
    (hp : 0 < p) (hpt : p < target) (ht160 : target < 2 ^ 160) (hL : L < 2 ^ 128)
    (h : computeSwapStep p target L a fee = some r) :
    p ≤ r.sqrtPriceNext ∧ r.sqrtPriceNext ≤ target ∧
      L * (r.sqrtPriceNext - p) ≤ r.amountIn * 2 ^ 96 ∧
      r.amountOut * (r.sqrtPriceNext * p) ≤ L * 2 ^ 96 * (r.sqrtPriceNext - p) := by
  have htp : ¬ target ≤ p := by omega
  have hin1 := getAmount1Delta_up_eq (a := p) (b := target) hL (by omega) ht160
  have hout0 := getAmount0Delta_down_eq (a := p) (b := target) hL (by omega)
  rw [Nat.min_eq_left (by omega), Nat.max_eq_right (by omega)] at hin1 hout0
  unfold computeSwapStep at h
  simp only [htp, decide_false, Bool.false_eq_true, ite_false] at h
  split at h
  · -- exact input
    generalize FullMath.mulDiv (wrapU 256 (-a)) (subW maxSwapFee fee) maxSwapFee = M at h
    cases M with
    | none => simp only [Option.map_none, reduceCtorEq] at h
    | some lessFee =>
      generalize hT : getAmount1Delta p target L true = T at h
      cases T with
      | none => simp only [Option.map_none, reduceCtorEq] at h
      | some A =>
        rw [hin1, Option.some.injEq] at hT
        have hAc : L * (target - p) ≤ A * 2 ^ 96 := by rw [← hT]; exact le_amount1Ceil_mul _ _ _
        simp only at h
        by_cases hle : A ≤ lessFee
        · simp only [hle, ite_true] at h
          have fin : ∀ f' : Nat, (Option.map
                (fun amountOut ↦ (⟨target, A, amountOut, f'⟩ : StepResult))
                (getAmount0Delta p target L false) = some r) →
              p ≤ r.sqrtPriceNext ∧ r.sqrtPriceNext ≤ target ∧
              L * (r.sqrtPriceNext - p) ≤ r.amountIn * 2 ^ 96 ∧
              r.amountOut * (r.sqrtPriceNext * p) ≤ L * 2 ^ 96 * (r.sqrtPriceNext - p) := by
            intro f' hr
            generalize hO : getAmount0Delta p target L false = O at hr
            cases O with
            | none => simp only [Option.map_none, reduceCtorEq] at hr
            | some out =>
              simp only [Option.map_some, Option.some.injEq] at hr
              subst hr
              rw [hout0, Option.some.injEq] at hO
              refine ⟨by simp only; omega, le_refl _, hAc, ?_⟩
              simp only
              rw [← hO]; exact amount0Floor_mul_le _ _ _
          by_cases hf : fee = maxSwapFee
          · simp only [hf, ite_true] at h
            exact fin _ h
          · simp only [hf, ite_false] at h
            generalize FullMath.mulDivRoundingUp A fee (subW maxSwapFee fee) = F at h
            cases F with
            | none => simp only [Option.map_none, reduceCtorEq] at h
            | some g =>
              simp only [Option.map_some] at h
              exact fin _ h
        · simp only [hle, ite_false] at h
          generalize hG : getNextSqrtPriceFromInput p L lessFee false = G at h
          cases G with
          | none => simp only [Option.map_none, reduceCtorEq] at h
          | some n =>
            simp only [Option.map_some] at h
            generalize hO : getAmount0Delta p n L false = O at h
            cases O with
            | none => simp only [Option.map_none, reduceCtorEq] at h
            | some out =>
              simp only [Option.map_some, Option.some.injEq] at h
              subst h
              simp only
              unfold getNextSqrtPriceFromInput at hG
              by_cases hpl : p = 0 ∨ L = 0
              · simp only [hpl, ite_true] at hG; simp only [Option.map_none, reduceCtorEq] at hG
              simp only [hpl, ite_false, Bool.false_eq_true] at hG
              have hLp : 0 < L := by omega
              obtain ⟨hpn, hb⟩ := next1_add_bounds hLp hG
              have hlt : lessFee * 2 ^ 96 < L * (target - p) :=
                lt_of_lt_ceilDiv (Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos 96)) (by rw [← amount1Ceil, hT]; omega)
              have hnt : n ≤ target := by
                by_contra hc
                have : (target - p + 1) * L ≤ (n - p) * L := Nat.mul_le_mul_right _ (by omega)
                have e : (target - p + 1) * L = L * (target - p) + L := by ring
                omega
              have hout := getAmount0Delta_down_eq (a := p) (b := n) hL (by omega)
              rw [Nat.min_eq_left hpn, Nat.max_eq_right hpn, hO, Option.some.injEq] at hout
              refine ⟨hpn, hnt, by rw [Nat.mul_comm L]; exact hb, ?_⟩
              rw [hout]; exact amount0Floor_mul_le _ _ _
  · -- exact output
    generalize a.toNat = rem at h
    generalize hT : getAmount0Delta p target L false = T at h
    cases T with
    | none => simp only [Option.map_none, reduceCtorEq] at h
    | some outT =>
      rw [hout0, Option.some.injEq] at hT
      simp only at h
      have fin : ∀ n o : Nat, p ≤ n → n ≤ target →
          o * (n * p) ≤ L * 2 ^ 96 * (n - p) →
          ((match getAmount1Delta p n L true with
            | none => none
            | some amountIn =>
              Option.map (fun f ↦ (⟨n, amountIn, o, f⟩ : StepResult))
                (FullMath.mulDivRoundingUp amountIn fee (subW maxSwapFee fee)) :
              Option StepResult) = some r) →
          p ≤ r.sqrtPriceNext ∧ r.sqrtPriceNext ≤ target ∧
            L * (r.sqrtPriceNext - p) ≤ r.amountIn * 2 ^ 96 ∧
            r.amountOut * (r.sqrtPriceNext * p) ≤ L * 2 ^ 96 * (r.sqrtPriceNext - p) := by
        intro n o hpn hnt ho hr
        have hI0 := getAmount1Delta_up_eq (a := p) (b := n) hL (by omega) (by omega)
        rw [Nat.min_eq_left hpn, Nat.max_eq_right hpn] at hI0
        generalize hI : getAmount1Delta p n L true = I at hr
        cases I with
        | none => simp only [Option.map_none, reduceCtorEq] at hr
        | some amountIn =>
          rw [hI0, Option.some.injEq] at hI
          simp only at hr
          generalize FullMath.mulDivRoundingUp amountIn fee (subW maxSwapFee fee) = F at hr
          cases F with
          | none => simp only [Option.map_none, reduceCtorEq] at hr
          | some g =>
            simp only [Option.map_some, Option.some.injEq] at hr
            subst hr
            refine ⟨hpn, hnt, ?_, ho⟩
            simp only
            rw [← hI]; exact le_amount1Ceil_mul _ _ _
      by_cases hge : rem ≥ outT
      · simp only [hge, ite_true] at h
        exact fin target outT (by omega) (le_refl _)
          (by rw [← hT]; exact amount0Floor_mul_le _ _ _) h
      · simp only [hge, ite_false] at h
        generalize hG : getNextSqrtPriceFromOutput p L rem false = G at h
        cases G with
        | none => simp only [Option.map_none, reduceCtorEq] at h
        | some n =>
          simp only [Option.map_some] at h
          unfold getNextSqrtPriceFromOutput at hG
          by_cases hpl : p = 0 ∨ L = 0
          · simp only [hpl, ite_true] at hG; simp only [Option.map_none, reduceCtorEq] at hG
          simp only [hpl, ite_false, Bool.false_eq_true] at hG
          have hLp : 0 < L := by omega
          obtain ⟨hpn, hap, hb1, hb2⟩ := next0_sub_bounds hLp hG
          have hlt : rem * (target * p) < L * 2 ^ 96 * (target - p) :=
            lt_of_lt_div (Nat.mul_pos (by omega) hp) (by rw [← amount0Floor, hT]; omega)
          have hnt : n ≤ target := by
            by_contra hc
            have h1 : (target + 1) * (L * 2 ^ 96 - rem * p) ≤ n * (L * 2 ^ 96 - rem * p) :=
              Nat.mul_le_mul_right _ (by omega)
            generalize L * 2 ^ 96 = N at hlt h1 hb2 hap
            zify [hpt.le, hap.le] at hlt h1 hb2
            ring_nf at hlt h1 hb2
            linarith
          refine fin n rem hpn hnt ?_ h
          generalize L * 2 ^ 96 = N at hb1 hap ⊢
          zify [hpn, hap.le] at hb1 ⊢
          ring_nf at hb1 ⊢
          linarith

end Blanc.CL.SwapMath
