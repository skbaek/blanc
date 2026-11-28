import Blanc.CL.StepLaws
import Blanc.CL.FeeGrowth

/-!
# The fee-split laws of v4's swap step (goal row C1, appendix E8)

The fee a step charges is divided between the protocol and the positions with no rounding in the
positions' favour:

* `computeSwapStep_fee`: a step's fee covers its rate, `(amountIn + feeAmount)·feePips ≤
  feeAmount·10^6`, in every branch (at 100% an exact-input step charges nothing when it reaches
  its target, and an exact-output step reverts);
* `calculateSwapFee_bounds`: for a valid protocol fee (`≤ 1000`) and LP fee (`≤ 10^6`) the
  combined fee is between the protocol fee and `10^6`;
* `protocolPart_le`: the protocol's part is at most the fee (so `lpPart` does not wrap);
* `lpPart_add`: the protocol's part and the positions' part add up to the fee;
* `growthCredit_mul_le`: the growth credited, times the liquidity, is at most the positions'
  part scaled by `2^128` (the credit rounds down).
-/

namespace Blanc.CL.SwapMath


open Jaune SqrtPriceMath

private theorem subW_maxSwapFee {f : Nat} (hf : f ≤ maxSwapFee) :
    subW maxSwapFee f = maxSwapFee - f :=
  subW_of_le hf (by unfold maxSwapFee; omega)

/-- `ceil(x·f / (10^6 − f))` covers the rate `f` on `x + fee`. -/
private theorem rate_of_ceil {x f g : Nat} (hf : f ≤ maxSwapFee)
    (h : FullMath.mulDivRoundingUp x f (subW maxSwapFee f) = some g) :
    (x + g) * f ≤ g * maxSwapFee := by
  have hb := (FullMath.mulDivRoundingUp_bounds h).1
  rw [subW_maxSwapFee hf] at hb
  have e : g * (maxSwapFee - f) + g * f = g * maxSwapFee := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hf]
  rw [Nat.add_mul]
  omega

/-- **A step's fee covers its rate**: `(amountIn + feeAmount)·feePips ≤ feeAmount·10^6`. -/
theorem computeSwapStep_fee {p target L : Nat} {a : Int} {fee : Nat} {r : StepResult}
    (hf : fee ≤ maxSwapFee) (h : computeSwapStep p target L a fee = some r) :
    (r.amountIn + r.feeAmount) * fee ≤ r.feeAmount * maxSwapFee := by
  unfold computeSwapStep at h
  generalize decide (target ≤ p) = zf at h
  dsimp only at h
  split at h
  · -- exact input
    have hrem := wrapU_lt 256 (-a)
    generalize wrapU 256 (-a) = rem at h hrem
    cases hM : FullMath.mulDiv rem (subW maxSwapFee fee) maxSwapFee with
    | none => rw [hM] at h; simp only [reduceCtorEq] at h
    | some lessFee =>
      rw [hM] at h
      dsimp only at h
      have hlf := FullMath.mulDiv_eq_some hM
      rw [subW_maxSwapFee hf] at hlf
      have hle : lessFee ≤ rem := by
        rw [hlf]
        calc rem * (maxSwapFee - fee) / maxSwapFee ≤ rem * maxSwapFee / maxSwapFee :=
              Nat.div_le_div_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
          _ = rem := Nat.mul_div_cancel _ (by unfold maxSwapFee; omega)
      cases hT : (if zf = true then getAmount0Delta target p L true
          else getAmount1Delta p target L true) with
      | none => rw [hT] at h; simp only [reduceCtorEq] at h
      | some A =>
        rw [hT] at h
        dsimp only at h
        have tail : ∀ (n i g : Nat), (i + g) * fee ≤ g * maxSwapFee →
            (Option.map (fun amountOut ↦ (⟨n, i, amountOut, g⟩ : StepResult))
              (if zf = true then getAmount1Delta n p L false
                else getAmount0Delta p n L false) = some r) →
            (r.amountIn + r.feeAmount) * fee ≤ r.feeAmount * maxSwapFee := by
          intro n i g hg hr
          cases hO : (if zf = true then getAmount1Delta n p L false
              else getAmount0Delta p n L false) with
          | none => rw [hO] at hr; simp only [Option.map_none, reduceCtorEq] at hr
          | some o =>
            rw [hO] at hr
            simp only [Option.map_some, Option.some.injEq] at hr
            subst hr
            exact hg
        by_cases hA : A ≤ lessFee
        · simp only [hA, ite_true] at h
          by_cases hmax : fee = maxSwapFee
          · simp only [hmax, ite_true] at h
            have h0 : lessFee = 0 := by
              rw [hlf, hmax, Nat.sub_self, Nat.mul_zero, Nat.zero_div]
            refine tail target A A ?_ h
            have : A = 0 := by omega
            rw [this]; simp only [Nat.zero_add, Nat.zero_mul, Nat.le_refl]
          · simp only [hmax, ite_false] at h
            cases hF : FullMath.mulDivRoundingUp A fee (subW maxSwapFee fee) with
            | none => rw [hF] at h; simp only [Option.map_none, reduceCtorEq] at h
            | some g =>
              rw [hF] at h
              simp only [Option.map_some] at h
              exact tail target A g (rate_of_ceil hf hF) h
        · simp only [hA, ite_false] at h
          cases hG : getNextSqrtPriceFromInput p L lessFee zf with
          | none => rw [hG] at h; simp only [Option.map_none, reduceCtorEq] at h
          | some n =>
            rw [hG] at h
            simp only [Option.map_some] at h
            refine tail n lessFee (subW rem lessFee) ?_ h
            rw [subW_of_le hle hrem, Nat.add_sub_cancel' hle]
            have h1 : lessFee * maxSwapFee ≤ rem * (maxSwapFee - fee) := by
              rw [hlf]; exact Nat.div_mul_le_self _ _
            have e : rem * (maxSwapFee - fee) + rem * fee = rem * maxSwapFee := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hf]
            rw [Nat.sub_mul]
            omega
  · -- exact output
    split at h
    · simp only [reduceCtorEq] at h
    split at h
    · simp only [reduceCtorEq] at h
    split at h
    · simp only [reduceCtorEq] at h
    rename_i i _
    cases hF : FullMath.mulDivRoundingUp i fee (subW maxSwapFee fee) with
    | none => rw [hF] at h; simp only [Option.map_none, reduceCtorEq] at h
    | some g =>
      rw [hF] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact rate_of_ceil hf hF

end Blanc.CL.SwapMath

namespace Blanc.CL

open Jaune

/-- **The combined fee** of a valid protocol fee (`≤ 1000`) and LP fee (`≤ 10^6`) lies between
the protocol fee and `10^6`. -/
theorem calculateSwapFee_bounds {p l : Nat} (hp : p ≤ 1000) (hl : l ≤ 1000000) :
    p ≤ ProtocolFeeLibrary.calculateSwapFee p l ∧
      ProtocolFeeLibrary.calculateSwapFee p l ≤ 1000000 := by
  unfold ProtocolFeeLibrary.calculateSwapFee ProtocolFeeLibrary.pipsDenominator
  have hp' : p % 4096 = p := Nat.mod_eq_of_lt (by omega)
  have hl' : l % 2 ^ 24 = l := Nat.mod_eq_of_lt (by omega)
  simp only [hp', hl']
  have hq1 : p * l / 1000000 ≤ p := by
    apply Nat.div_le_of_le_mul
    calc p * l ≤ p * 1000000 := Nat.mul_le_mul_left _ hl
      _ = 1000000 * p := Nat.mul_comm _ _
  -- `(10^6 − p)(10^6 − l) ≥ 0`, so `p·l ≥ 10^6·(p + l − 10^6)`
  have hq3 : p * l / 1000000 ≤ l := by
    apply Nat.div_le_of_le_mul
    calc p * l ≤ 1000000 * l := Nat.mul_le_mul_right _ (by omega)
      _ = 1000000 * l := rfl
  have hq2 : p + l ≤ 1000000 + p * l / 1000000 := by
    have hm : (1000000 - p) * (1000000 - l) + 1000000 * (p + l) = 1000000 * 1000000 + p * l := by
      zify [show p ≤ 1000000 by omega, hl]; ring
    have := Nat.div_add_mod (p * l) 1000000
    have := Nat.mod_lt (p * l) (show 0 < 1000000 by omega)
    omega
  have hv : (((p + l : Nat) : Int) - ((p * l / 1000000 : Nat) : Int))
      = ((p + l - p * l / 1000000 : Nat) : Int) := by
    omega
  rw [hv, wrapU_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The fees of a swap**, from valid fee fields (each direction's protocol fee at most `1000` pips,
the stored LP fee at most `100%`): the protocol's share is at most the swap fee, which is at most
`100%`. -/
theorem swapFees_bounds {pp : Nat} {zf : Bool} {lpf ov pf lp sf : Nat} (h1 : pp % 4096 ≤ 1000)
    (h2 : pp / 4096 ≤ 1000) (h3 : lpf ≤ LPFeeLibrary.maxLPFee)
    (h : swapFees pp zf lpf ov = some (pf, lp, sf)) :
    pf ≤ sf ∧ pf ≤ 1000 ∧ sf ≤ SwapMath.maxSwapFee := by
  unfold swapFees at h
  obtain ⟨l, hl, he⟩ := Option.map_eq_some_iff.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have hl' : l ≤ 1000000 := by
    split at hl
    · unfold LPFeeLibrary.removeOverrideFlagAndValidate at hl
      dsimp only at hl
      split at hl
      · rename_i hc; rw [Option.some.injEq] at hl; rw [← hl]; exact hc
      · cases hl
    · rw [Option.some.injEq] at hl; rw [← hl]; exact h3
  have hp : (if zf then ProtocolFeeLibrary.getZeroForOneFee pp
      else ProtocolFeeLibrary.getOneForZeroFee pp) ≤ 1000 := by
    unfold ProtocolFeeLibrary.getZeroForOneFee ProtocolFeeLibrary.getOneForZeroFee
    split
    · exact h1
    · exact le_trans (Nat.mod_le _ _) h2
  generalize (if zf then ProtocolFeeLibrary.getZeroForOneFee pp
      else ProtocolFeeLibrary.getOneForZeroFee pp) = p at hp ⊢
  have hmax : SwapMath.maxSwapFee = 1000000 := rfl
  by_cases h0 : p = 0
  · rw [if_pos h0]; exact ⟨by omega, hp, by omega⟩
  · rw [if_neg h0]
    obtain ⟨c1, c2⟩ := calculateSwapFee_bounds hp hl'
    exact ⟨c1, hp, by omega⟩

/-- **The protocol's part is at most the step's fee**, given the step's rate law, a protocol fee
at most the combined fee, and no wrap in `(in + fee)·protocolFee`. -/
theorem protocolPart_le {pf sf i g : Nat} (hpf : pf ≤ sf) (hrate : (i + g) * sf ≤ g * 1000000)
    (hw : (i + g) * pf < 2 ^ 256) (hig : i + g < 2 ^ 256) :
    protocolPart pf sf i g ≤ g := by
  unfold protocolPart
  split
  · exact Nat.zero_le _
  split
  · exact le_refl _
  unfold mulW addW ProtocolFeeLibrary.pipsDenominator
  rw [Nat.mod_eq_of_lt hig, Nat.mod_eq_of_lt hw]
  apply Nat.div_le_of_le_mul
  calc (i + g) * pf ≤ (i + g) * sf := Nat.mul_le_mul_left _ hpf
    _ ≤ g * 1000000 := hrate
    _ = 1000000 * g := Nat.mul_comm _ _

/-- **The two parts add up to the fee** when the protocol's part is at most it. -/
theorem lpPart_add {pf sf i g : Nat} (hle : protocolPart pf sf i g ≤ g) (hg : g < 2 ^ 256) :
    lpPart pf sf i g + protocolPart pf sf i g = g := by
  unfold lpPart
  rw [subW_of_le hle hg]
  omega

/-- **The growth credit rounds down**: credit times liquidity is at most the amount scaled by
`2^128`. -/
theorem growthCredit_mul_le {x L : Nat} (hL : L ≠ 0) (hx : x < 2 ^ 128) :
    growthCredit x L * L ≤ x * 2 ^ 128 := by
  rw [growthCredit_eq hL hx]
  exact Nat.div_mul_le_self _ _

end Blanc.CL
