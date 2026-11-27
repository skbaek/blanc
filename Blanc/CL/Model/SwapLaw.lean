import Blanc.CL.Model.SwapStepLeft
import Blanc.CL.Model.SwapStepRight

/-!
# Fact (i) for a whole swap

`swapWith_law`: a swap that returns, from a well-formed pool with valid fees (`FeesValid`) and an
`int256` amount, leaves a well-formed pool, and on each side raises the potential, plus what it
hands the protocol, by at most what it charges. No termination theorem is used: the induction
(`swapLoop_inv`) is over the loop's successful unfolding, one `swapStep` per iteration
(`step_left`, `step_right`). The per-step bound the step laws need (`amountIn + feeAmount ≤
2^127`) comes from the swap having returned: its final `toInt128` of the input side's total.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath SwapMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-- The fee fields are what the setters and `initPool` allow: each direction's protocol fee at
most `1000` pips, the LP fee at most `100%`. -/
def FeesValid (s : Pool K) : Prop :=
  s.protocolFee % 4096 ≤ 1000 ∧ s.protocolFee / 4096 ≤ 1000 ∧ s.lpFee ≤ LPFeeLibrary.maxLPFee

theorem swapFees_bounds {s : Pool K} (hv : FeesValid s) {zf : Bool} {ov pf lp sf : Nat}
    (h : swapFees s.protocolFee zf s.lpFee ov = some (pf, lp, sf)) :
    pf ≤ sf ∧ pf ≤ 1000 ∧ sf ≤ maxSwapFee := by
  obtain ⟨h1, h2, h3⟩ := hv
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
  have hp : (if zf then ProtocolFeeLibrary.getZeroForOneFee s.protocolFee
      else ProtocolFeeLibrary.getOneForZeroFee s.protocolFee) ≤ 1000 := by
    unfold ProtocolFeeLibrary.getZeroForOneFee ProtocolFeeLibrary.getOneForZeroFee
    split
    · exact h1
    · exact le_trans (Nat.mod_le _ _) h2
  generalize (if zf then ProtocolFeeLibrary.getZeroForOneFee s.protocolFee
      else ProtocolFeeLibrary.getOneForZeroFee s.protocolFee) = p at hp ⊢
  have hmax : maxSwapFee = 1000000 := rfl
  by_cases h0 : p = 0
  · rw [if_pos h0]; exact ⟨by omega, hp, by omega⟩
  · rw [if_neg h0]
    obtain ⟨c1, c2⟩ := calculateSwapFee_bounds hp hl'
    exact ⟨c1, hp, by omega⟩

/-- The steps of a returning loop extend the steps it started from. -/
theorem swapLoop_steps {s : Pool K} {q : SwapParams} {pf sf : Nat} :
    ∀ (n : Nat) (r rf : SwapRun), swapLoop s q pf sf n r = .ok rf → ∃ l, rf.steps = l ++ r.steps
  | 0, r, rf, h => by
    unfold swapLoop at h
    split at h
    · cases h; exact ⟨[], rfl⟩
    · cases h
  | n + 1, r, rf, h => by
    unfold swapLoop at h
    split at h
    · cases h; exact ⟨[], rfl⟩
    · cases hs : swapStep s q pf sf r with
      | none => rw [hs] at h; cases h
      | some r' =>
        rw [hs] at h
        obtain ⟨l, hl⟩ := swapLoop_steps n r' rf h
        obtain ⟨_, _, _, _, -, -, -, -, -, -, ⟨cr, hsteps⟩, -, -⟩ := swapStep_spec hs
        exact ⟨l ++ [_], by rw [hl, hsteps, List.append_assoc, List.singleton_append]⟩

/-- **The loop keeps the run's invariant, and its law when the total input stays within
`2^127`.** -/
theorem swapLoop_inv {s : Pool K} {q : SwapParams} {pf sf : Nat} (C : SwapCtx q pf sf) :
    ∀ (n : Nat) (r rf : SwapRun), RunInv s q r → swapLoop s q pf sf n r = .ok rf →
      RunInv s q rf ∧ (RunLaw s q r → paidSum rf.steps ≤ 2 ^ 127 → RunLaw s q rf)
  | 0, r, rf, I, h => by
    unfold swapLoop at h
    split at h
    · cases h; exact ⟨I, fun L _ => L⟩
    · cases h
  | n + 1, r, rf, I, h => by
    unfold swapLoop at h
    split at h
    · cases h; exact ⟨I, fun L _ => L⟩
    · rename_i hne
      cases hs : swapStep s q pf sf r with
      | none => rw [hs] at h; cases h
      | some r' =>
        rw [hs] at h
        have hstep : RunInv s q r' ∧ (RunLaw s q r → paidSum r'.steps ≤ 2 ^ 127 → RunLaw s q r') := by
          cases hz : q.zeroForOne
          · exact step_right C hz I hne hs
          · exact step_left C hz I hne hs
        obtain ⟨I', hL'⟩ := hstep
        obtain ⟨If, hLf⟩ := swapLoop_inv C n r' rf I' h
        obtain ⟨l, hl⟩ := swapLoop_steps n r' rf h
        refine ⟨If, fun L hb => hLf (hL' L ?_) hb⟩
        rw [hl, paidSum_append] at hb
        omega

/-- The run a swap's loop starts from. -/
def run0 (s : Pool K) (q : SwapParams) : SwapRun :=
  { remaining := q.amountSpecified, calculated := 0, sqrtPrice := s.sqrtPrice, tick := s.tick,
    liquidity := s.liquidity, feeGrowth := (if q.zeroForOne then s.global0 else s.global1),
    amountToProtocol := 0, ticks := s.ticks, steps := [] }

theorem run0_pool (s : Pool K) (q : SwapParams) : (run0 s q).pool s q.zeroForOne = s := by
  unfold SwapRun.pool run0
  cases q.zeroForOne <;> rfl

/-- What a returning swap is made of. -/
theorem swapWith_ok {s : Pool K} {q : SwapParams} {fuel : Nat} {o : SwapOut K}
    (h0 : q.amountSpecified ≠ 0) (h : swapWith fuel s q = .ok o) :
    ∃ pf lp sf rf, swapFees s.protocolFee q.zeroForOne s.lpFee q.lpFeeOverride = some (pf, lp, sf) ∧
      (if q.zeroForOne then q.sqrtPriceLimit < s.sqrtPrice ∧ minSqrtPrice < q.sqrtPriceLimit
        else s.sqrtPrice < q.sqrtPriceLimit ∧ q.sqrtPriceLimit < maxSqrtPrice) ∧
      swapLoop s q pf sf fuel (run0 s q) = .ok rf ∧ o.pool = rf.pool s q.zeroForOne ∧
      InI 128 (wrapI 256 (q.amountSpecified - rf.remaining)) ∧ InI 128 rf.calculated ∧
      o.charge.protocol (inSide q.zeroForOne) = rf.amountToProtocol ∧
      o.charge.protocol (outSide q.zeroForOne) = 0 ∧
      o.charge.amount (inSide q.zeroForOne) = -(if 0 < q.amountSpecified then rf.calculated
        else wrapI 256 (q.amountSpecified - rf.remaining)) ∧
      o.charge.amount (outSide q.zeroForOne) = -(if 0 < q.amountSpecified
        then wrapI 256 (q.amountSpecified - rf.remaining) else rf.calculated) := by
  unfold swapWith at h
  rcases hf : swapFees s.protocolFee q.zeroForOne s.lpFee q.lpFeeOverride with _ | ⟨pf, lp, sf⟩
  · rw [hf] at h; cases h
  rw [hf] at h
  dsimp only at h
  by_cases h1 : maxSwapFee ≤ sf ∧ 0 < q.amountSpecified
  · rw [if_pos h1] at h; cases h
  rw [if_neg h1, if_neg h0] at h
  by_cases h3 : q.zeroForOne = true ∧ (s.sqrtPrice ≤ q.sqrtPriceLimit ∨ q.sqrtPriceLimit ≤ minSqrtPrice)
  · rw [if_pos h3] at h; cases h
  rw [if_neg h3] at h
  by_cases h4 : (!q.zeroForOne) = true ∧ (q.sqrtPriceLimit ≤ s.sqrtPrice ∨ maxSqrtPrice ≤ q.sqrtPriceLimit)
  · rw [if_pos h4] at h; cases h
  rw [if_neg h4] at h
  split at h
  · cases h
  · cases h
  rename_i rf hl
  split at h
  · cases h
  rename_i d hd
  cases h
  refine ⟨pf, lp, sf, rf, rfl, ?_, hl, rfl, ?_⟩
  · cases hz : q.zeroForOne
    · rw [hz] at h4; simp only [Bool.not_false, true_and, not_or, not_le] at h4
      rw [if_neg Bool.false_ne_true]; exact h4
    · rw [hz] at h3; simp only [true_and, not_or, not_le] at h3
      rw [if_pos rfl]; exact h3
  · split at hd
    all_goals
      split at hd
      · rename_i hc _ _ a b ha hb
        rw [Option.some.injEq] at hd
        subst hd
        obtain ⟨ea, ia⟩ := toInt128_some ha
        obtain ⟨eb, ib⟩ := toInt128_some hb
        subst ea eb
        refine ⟨by first | exact ia | exact ib, by first | exact ia | exact ib, ?_⟩
        cases hz : q.zeroForOne <;> rw [hz] at hc <;> by_cases hneg : q.amountSpecified < 0 <;>
          simp only [hneg, decide_true, decide_false, Bool.bne_true, Bool.bne_false, Bool.not_true,
            Bool.not_false, Bool.false_eq_true, not_true_eq_false, not_false_eq_true] at hc <;>
          simp (config := { decide := true }) only [Charge.protocol, Charge.amount, inSide, outSide,
            hz, Bool.false_eq_true, ite_true, ite_false] <;>
          refine ⟨trivial, trivial, ?_, ?_⟩ <;> split_ifs <;> omega
      · cases hd

theorem side_cases (zf : Bool) (i : Fin 2) : i = inSide zf ∨ i = outSide zf := by
  revert i; cases zf <;> decide

/-- **Fact (i) for a swap**, and the swap keeps the storage facts: a swap that returns, from a
well-formed pool with valid fees and an `int256` amount, leaves a well-formed pool, and on each
side the potential plus what the swap hands the protocol rises by at most what it charges. -/
theorem swapWith_law {s : Pool K} {q : SwapParams} {fuel : Nat} {o : SwapOut K}
    (wf : WellFormed s) (hv : FeesValid s)
    (ha1 : -2 ^ 255 ≤ q.amountSpecified) (ha2 : q.amountSpecified < 2 ^ 255)
    (h : swapWith fuel s q = .ok o) :
    WellFormed o.pool ∧
      ∀ i, o.pool.potential i + o.charge.protocol i ≤ s.potential i + o.charge.amount i := by
  by_cases h0 : q.amountSpecified = 0
  · unfold swapWith at h
    rcases hf : swapFees s.protocolFee q.zeroForOne s.lpFee q.lpFeeOverride with _ | ⟨pf, lp, sf⟩
    · rw [hf] at h; cases h
    rw [hf] at h
    dsimp only at h
    by_cases h1 : maxSwapFee ≤ sf ∧ 0 < q.amountSpecified
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1, if_pos h0] at h
    cases h
    refine ⟨wf, fun i => ?_⟩
    unfold Charge.protocol Charge.amount
    split <;> simp only [Nat.cast_zero, Int.cast_zero, add_zero, le_refl]
  obtain ⟨pf, lp, sf, rf, hf, hlim2, hl, hpool, hI1, hI2, hp1, hp2, hc1, hc2⟩ := swapWith_ok h0 h
  obtain ⟨hpf, hpf1, hsf⟩ := swapFees_bounds hv hf
  have hlim : if q.zeroForOne then minSqrtPrice < q.sqrtPriceLimit
      else q.sqrtPriceLimit < maxSqrtPrice := by
    cases hz : q.zeroForOne
    · rw [hz, if_neg Bool.false_ne_true] at hlim2; rw [if_neg Bool.false_ne_true]; exact hlim2.2
    · rw [hz, if_pos rfl] at hlim2; rw [if_pos rfl]; exact hlim2.2
  have hlim0 : if q.zeroForOne then q.sqrtPriceLimit ≤ s.sqrtPrice
      else s.sqrtPrice ≤ q.sqrtPriceLimit := by
    cases hz : q.zeroForOne
    · rw [hz, if_neg Bool.false_ne_true] at hlim2; rw [if_neg Bool.false_ne_true]; omega
    · rw [hz, if_pos rfl] at hlim2; rw [if_pos rfl]; omega
  have C : SwapCtx q pf sf := ⟨hpf, hpf1, hsf, ha1, ha2, hlim⟩
  have I0 : RunInv s q (run0 s q) := by
    refine ⟨by rw [run0_pool]; exact wf, fun _ => rfl, hlim0, fun hpos => ?_, fun hpos => ?_,
      le_refl _⟩
    · exact ⟨by simp only [run0, outSum, List.map_nil, List.sum_nil, Nat.cast_zero, sub_zero],
        le_of_lt hpos,
        by simp only [run0, paidSum, List.map_nil, List.sum_nil, Nat.cast_zero, neg_zero]⟩
    · exact ⟨by simp only [run0, paidSum, List.map_nil, List.sum_nil, Nat.cast_zero, add_zero],
        by show q.amountSpecified ≤ 0; omega,
        by simp only [run0, outSum, List.map_nil, List.sum_nil, Nat.cast_zero]⟩
  have L0 : RunLaw s q (run0 s q) := by
    constructor <;> rw [run0_pool] <;>
      simp only [run0, protSum, paidSum, outSum, List.map_nil, List.sum_nil, Nat.cast_zero,
        add_zero, sub_zero, le_refl]
  obtain ⟨I, hLaw⟩ := swapLoop_inv C fuel (run0 s q) rf I0 hl
  have key : paidSum rf.steps ≤ 2 ^ 127 ∧
      o.charge.amount (inSide q.zeroForOne) = (paidSum rf.steps : Int) ∧
      o.charge.amount (outSide q.zeroForOne) = -(outSum rf.steps : Int) := by
    rw [hc1, hc2]
    by_cases hpos : 0 < q.amountSpecified
    · obtain ⟨e1, e2, e3⟩ := I.out hpos
      rw [if_pos hpos, if_pos hpos] at *
      have hw : wrapI 256 (q.amountSpecified - rf.remaining) = (outSum rf.steps : Int) :=
        by rw [wrapI256_of (by omega) (by omega)]; omega
      unfold InI at hI2
      rw [e3] at hI2 ⊢
      rw [hw]
      exact ⟨by omega, by omega, rfl⟩
    · obtain ⟨e1, e2, e3⟩ := I.inn hpos
      rw [if_neg hpos, if_neg hpos] at *
      have hw : wrapI 256 (q.amountSpecified - rf.remaining) = -(paidSum rf.steps : Int) :=
        by rw [wrapI256_of (by omega) (by omega)]; omega
      unfold InI at hI1
      rw [hw] at hI1 ⊢
      rw [e3]
      exact ⟨by omega, by omega, rfl⟩
  obtain ⟨hb, ka, kb⟩ := key
  have L := hLaw L0 hb
  have hprot := I.prot
  rw [hpool]
  refine ⟨I.wf, fun i => ?_⟩
  rcases side_cases q.zeroForOne i with rfl | rfl
  · rw [hp1, ka]
    have := L.lawIn
    have hq : (rf.amountToProtocol : ℚ) ≤ protSum rf.steps := by exact_mod_cast hprot
    push_cast
    linarith
  · rw [hp2, kb]
    have := L.lawOut
    push_cast
    linarith

end Blanc.CL.Model
