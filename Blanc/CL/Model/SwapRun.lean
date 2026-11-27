import Blanc.CL.Model.SwapSpec
import Blanc.CL.Model.SwapStretch
import Blanc.CL.Model.Bitmap
import Blanc.CL.Model.StepAmounts

/-!
# A swap run, its pool, and what one iteration keeps

The pool a run stands for (`SwapRun.pool`, the shape `swapWith` returns), the running sums over
its recorded steps (`paidSum`, `outSum`, `protSum`), the swap's fixed context (`SwapCtx`), and
the run's invariant (`RunInv`: the pool is well formed, gross liquidity is the start's, the
price has not passed the limit, the remaining and calculated amounts are the running sums, the
protocol amount is at most its sum) and law (`RunLaw`: fact (i) from the start to the run).

`amounts_step`: one iteration keeps the amount parts of the invariant (no wrap: the remaining
amount never passes zero and stays an `int256`). The pool equalities `pool_stretch_*` and
`pool_cross_*` say what one iteration does to the run's pool, in the terms of `Stretch` and
`Crossing`.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath SwapMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-- The pool a run stands for, as `swapWith` builds it from the run. -/
def SwapRun.pool (s : Pool K) (zf : Bool) (r : SwapRun) : Pool K :=
  { s with sqrtPrice := r.sqrtPrice, tick := r.tick, liquidity := r.liquidity, ticks := r.ticks,
           global0 := if zf then r.feeGrowth else s.global0,
           global1 := if zf then s.global1 else r.feeGrowth }

/-- Input plus fee, summed over steps. -/
def paidSum (l : List StepRecord) : Nat := (l.map fun x => x.amountIn + x.feeAmount).sum
/-- Output, summed over steps. -/
def outSum (l : List StepRecord) : Nat := (l.map fun x => x.amountOut).sum
/-- The protocol's part, summed over steps. -/
def protSum (l : List StepRecord) : Nat := (l.map fun x => x.protocol).sum

theorem paidSum_cons (x : StepRecord) (l) : paidSum (x :: l) = x.amountIn + x.feeAmount + paidSum l := by
  simp only [paidSum, List.map_cons, List.sum_cons]
theorem outSum_cons (x : StepRecord) (l) : outSum (x :: l) = x.amountOut + outSum l := by
  simp only [outSum, List.map_cons, List.sum_cons]
theorem protSum_cons (x : StepRecord) (l) : protSum (x :: l) = x.protocol + protSum l := by
  simp only [protSum, List.map_cons, List.sum_cons]
theorem paidSum_append (l m : List StepRecord) : paidSum (l ++ m) = paidSum l + paidSum m := by
  simp only [paidSum, List.map_append, List.sum_append]

/-- The input side and output side of a swap. -/
def inSide (zf : Bool) : Fin 2 := if zf then 0 else 1
def outSide (zf : Bool) : Fin 2 := if zf then 1 else 0

/-- What a swap fixes before its loop (from `swapWith`'s checks, the fees in force, and the
amount being an `int256`). -/
structure SwapCtx (q : SwapParams) (pf sf : Nat) : Prop where
  hpf : pf ≤ sf
  hpf1 : pf ≤ 1000
  hsf : sf ≤ maxSwapFee
  aLo : -2 ^ 255 ≤ q.amountSpecified
  aHi : q.amountSpecified < 2 ^ 255
  lim : if q.zeroForOne then minSqrtPrice < q.sqrtPriceLimit else q.sqrtPriceLimit < maxSqrtPrice

/-- What a run keeps. -/
structure RunInv (s : Pool K) (q : SwapParams) (r : SwapRun) : Prop where
  wf : WellFormed (r.pool s q.zeroForOne)
  gross : ∀ t, (r.ticks t).gross = (s.ticks t).gross
  lim : if q.zeroForOne then q.sqrtPriceLimit ≤ r.sqrtPrice else r.sqrtPrice ≤ q.sqrtPriceLimit
  out : 0 < q.amountSpecified → r.remaining = q.amountSpecified - outSum r.steps ∧
    0 ≤ r.remaining ∧ r.calculated = -(paidSum r.steps : Int)
  inn : ¬ 0 < q.amountSpecified → r.remaining = q.amountSpecified + paidSum r.steps ∧
    r.remaining ≤ 0 ∧ r.calculated = outSum r.steps
  prot : r.amountToProtocol ≤ protSum r.steps

/-- Fact (i) from the start of the swap to the run. -/
structure RunLaw (s : Pool K) (q : SwapParams) (r : SwapRun) : Prop where
  lawIn : (r.pool s q.zeroForOne).potential (inSide q.zeroForOne) + (protSum r.steps : ℚ)
    ≤ s.potential (inSide q.zeroForOne) + (paidSum r.steps : ℚ)
  lawOut : (r.pool s q.zeroForOne).potential (outSide q.zeroForOne)
    ≤ s.potential (outSide q.zeroForOne) - (outSum r.steps : ℚ)

/-! ### Small facts -/

theorem toInt256_some {x : Nat} {y : Int} (h : toInt256 x = some y) : y = x ∧ x < 2 ^ 255 := by
  unfold toInt256 at h
  split at h
  · rename_i hx; exact ⟨(Option.some.inj h).symm, hx⟩
  · cases h

theorem checkedAddW_some {a b c : Nat} (h : checkedAddW a b = some c) : c = a + b := by
  unfold checkedAddW at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem checkedI_some {n : Nat} {x y : Int} (h : checkedI n x = some y) : y = x := by
  unfold checkedI at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem toInt128_some {x y : Int} (h : toInt128 x = some y) : y = x ∧ InI 128 x := by
  unfold toInt128 at h
  split at h
  · rename_i hx; exact ⟨(Option.some.inj h).symm, hx⟩
  · cases h

theorem wrapI256_of {x : Int} (h1 : -2 ^ 255 ≤ x) (h2 : x < 2 ^ 255) : wrapI 256 x = x :=
  wrapI_of_inI (by norm_num only) (by unfold InI; norm_num only; omega)

theorem addW_le (a b : Nat) : addW a b ≤ a + b := Nat.mod_le _ _

/-- A tick's net liquidity is at most its gross in size. -/
theorem net_abs_le {s : Pool K} (wf : WellFormed s) (t : Int) :
    -((s.ticks t).gross : Int) ≤ (s.ticks t).net ∧ (s.ticks t).net ≤ (s.ticks t).gross := by
  have hg := wf.gross t
  have hn := wf.net t
  have h1 : 0 ≤ s.liqSum (fun k => lower k = t) :=
    Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  have h2 : 0 ≤ s.liqSum (fun k => upper k = t) :=
    Finset.sum_nonneg (fun _ _ => Int.natCast_nonneg _)
  constructor <;> omega

/-! ### One iteration's amounts -/

theorem amounts_step {s : Pool K} {q : SwapParams} {pf sf : Nat} {r r' : SwapRun} {p tg L : Nat}
    {st : StepResult} {x : StepRecord} {D : Nat} (C : SwapCtx q pf sf) (I : RunInv s q r)
    (hne : r.remaining ≠ 0)
    (hst : computeSwapStep p tg L r.remaining sf = some st) (hamt : AmountStep q st r r')
    (hsteps : r'.steps = x :: r.steps) (hxi : x.amountIn = st.amountIn)
    (hxo : x.amountOut = st.amountOut) (hxf : x.feeAmount = st.feeAmount) (hxp : x.protocol = D)
    (hatp : r'.amountToProtocol = addW r.amountToProtocol D) :
    (0 < q.amountSpecified → r'.remaining = q.amountSpecified - outSum r'.steps ∧
      0 ≤ r'.remaining ∧ r'.calculated = -(paidSum r'.steps : Int)) ∧
    (¬ 0 < q.amountSpecified → r'.remaining = q.amountSpecified + paidSum r'.steps ∧
      r'.remaining ≤ 0 ∧ r'.calculated = outSum r'.steps) ∧
    r'.amountToProtocol ≤ protSum r'.steps := by
  have aLo := C.aLo
  have aHi := C.aHi
  rw [hsteps, paidSum_cons, outSum_cons, protSum_cons, hxi, hxo, hxf, hxp]
  refine ⟨fun hpos => ?_, fun hpos => ?_, ?_⟩
  · obtain ⟨e1, e2, e3⟩ := I.out hpos
    obtain ⟨o, paid, paid', ho, hrem, hpaid, hpaid', hcalc⟩ := hamt.1 hpos
    have hle := computeSwapStep_exactOut_le (by omega) hst
    obtain ⟨ho1, -⟩ := toInt256_some ho
    have hp1 := checkedAddW_some hpaid
    obtain ⟨hp2, -⟩ := toInt256_some hpaid'
    have hc := checkedI_some hcalc
    subst ho1 hp1 hp2
    rw [wrapI256_of (by omega) (by omega)] at hrem
    refine ⟨by rw [hrem]; push_cast; omega, by omega, by rw [hc]; push_cast; omega⟩
  · obtain ⟨e1, e2, e3⟩ := I.inn hpos
    obtain ⟨paid, o, hpaid, hrem, ho, hcalc⟩ := hamt.2 hpos
    have hle := computeSwapStep_exactIn_le C.hsf (by omega) hst
    have hA := wrapU_emod 256 (-r.remaining)
    have hA' : (wrapU 256 (-r.remaining) : Int) = -r.remaining := by rw [hA]; omega
    have hadd : addW st.amountIn st.feeAmount = st.amountIn + st.feeAmount := by
      unfold addW; omega
    rw [hadd] at hpaid
    obtain ⟨hp1, -⟩ := toInt256_some hpaid
    obtain ⟨ho1, -⟩ := toInt256_some ho
    have hc := checkedI_some hcalc
    subst hp1 ho1
    rw [wrapI256_of (by omega) (by omega)] at hrem
    refine ⟨by rw [hrem]; push_cast; omega, by omega, by rw [hc]; push_cast; omega⟩
  · have := I.prot
    have := addW_le r.amountToProtocol D
    omega

/-! ### What one iteration does to the run's pool -/

theorem pool_stretch_left {s : Pool K} {r r' : SwapRun} {G : Nat}
    (hfg : r'.feeGrowth = r.feeGrowth + G) (hl : r'.liquidity = r.liquidity)
    (ht : r'.ticks = r.ticks) :
    r'.pool s true = (r.pool s true).afterStretch r'.sqrtPrice r'.tick G 0 := by
  unfold SwapRun.pool Pool.afterStretch
  rw [hfg, hl, ht]
  simp only [ite_true, add_zero]

theorem pool_stretch_right {s : Pool K} {r r' : SwapRun} {G : Nat}
    (hfg : r'.feeGrowth = r.feeGrowth + G) (hl : r'.liquidity = r.liquidity)
    (ht : r'.ticks = r.ticks) :
    r'.pool s false = (r.pool s false).afterStretch r'.sqrtPrice r'.tick 0 G := by
  unfold SwapRun.pool Pool.afterStretch
  rw [hfg, hl, ht]
  simp only [Bool.false_eq_true, ite_false, add_zero]

theorem pool_cross_left {s : Pool K} {r r' : SwapRun} {G : Nat} {T t1 : Int}
    (hfg : r'.feeGrowth = r.feeGrowth + G)
    (ht : r'.ticks = Function.update r.ticks T (crossedTick s true r'.feeGrowth (r.ticks T))) :
    r'.pool s true
      = ((r.pool s true).afterStretch r'.sqrtPrice t1 G 0).cross T r'.tick r'.liquidity := by
  unfold SwapRun.pool Pool.afterStretch Pool.cross Pool.flipped
  rw [ht, hfg]
  unfold crossedTick
  simp only [ite_true, add_zero]

theorem pool_cross_right {s : Pool K} {r r' : SwapRun} {G : Nat} {T t1 : Int}
    (hfg : r'.feeGrowth = r.feeGrowth + G)
    (ht : r'.ticks = Function.update r.ticks T (crossedTick s false r'.feeGrowth (r.ticks T))) :
    r'.pool s false
      = ((r.pool s false).afterStretch r'.sqrtPrice t1 0 G).cross T r'.tick r'.liquidity := by
  unfold SwapRun.pool Pool.afterStretch Pool.cross Pool.flipped
  rw [ht, hfg]
  unfold crossedTick
  simp only [Bool.false_eq_true, ite_false, add_zero]

/-- A run's bitmap is the start's: the swap changes no gross liquidity. -/
theorem run_bitmap {s : Pool K} {zf : Bool} {r : SwapRun}
    (hg : ∀ t, (r.ticks t).gross = (s.ticks t).gross) : (r.pool s zf).bitmapWord = s.bitmapWord :=
  bitmapWord_congr rfl hg

/-- Composing one step's law with the run's. -/
theorem law_compose {a0 a1 b0 b1 c0 c1 : ℚ} {D I O : ℚ} {protR paidR outR : ℚ}
    (hIn : a1 + D ≤ a0 + I) (hOut : b1 ≤ b0 - O)
    (lIn : a0 + protR ≤ c0 + paidR) (lOut : b0 ≤ c1 - outR) :
    a1 + (D + protR) ≤ c0 + (I + paidR) ∧ b1 ≤ c1 - (O + outR) :=
  ⟨by linarith, by linarith⟩

end Blanc.CL.Model
