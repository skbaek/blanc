import Blanc.CL.Model.RefinesWitness
import Blanc.CL.Model.SwapSpec
import Blanc.CL.SwapFuel

/-!
# The model's swap simulates the reviewed swap specification

Finding 2 of the model's review: the model's swap (`Blanc.CL.Model.swapWith`, a transcription of
`Pool.swap` carrying ghost counters) was tied neither to the reviewed specification
`Blanc.CL.swapWith` on the stored words nor to its fuel theorem `swap_ne_outOfFuel`, so the
model's law said nothing about a swap that runs out of fuel.

* `swapWith_sim`: for a well-formed pool `s` and a view `v` with `ViewRefines v s` (the view part
  of `Refines`), for **every** fuel, the two swaps end alike: both return, with the same delta,
  protocol amount, fee and step credits, and the specification's final view refines the model's
  final pool; or both revert; or both run out of fuel.
* `swap_ne_outOfFuel`: under the invariant and for an `int256` amount, the model's swap never
  runs out of fuel (from the specification's `Blanc.CL.swap_ne_outOfFuel` on the model's own
  image `s.toView`).
* `run_swap`: what `PoolOp.run` then says of a swap: for storage refining the pool, if the
  specification's swap returns, so does the operation, with the specification's delta, and the
  law applies to it; if the specification reverts, so does the operation.

The relation carried through the loop is `RunSim`: the specification's loop state has the
model's run's amounts, price, tick and liquidity, the input side's growth modulo `2^256`, the tick
records at every `int24` tick (outside growths modulo `2^256`), and the credits the model's step
records give. The only reads of the view a step makes outside these are the bitmap (at the word
of a tick in `[MIN_TICK − 1, MAX_TICK]`, an `int16` word position: `nextInit_congr`) and the
global growth of the side not paid in.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath SwapMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-! ### The bitmap search reads one `int16` word -/

theorem nextInit_congr {bm bm' : Int → Nat} {τ sp : Int} (hs1 : 1 ≤ sp) (hs2 : sp ≤ 32767)
    (ht1 : -887273 ≤ τ) (ht2 : τ ≤ 887272) (h : ∀ w, InI 16 w → bm w = bm' w) (lte : Bool) :
    TickBitmap.nextInitializedTickWithinOneWord bm τ sp lte
      = TickBitmap.nextInitializedTickWithinOneWord bm' τ sp lte := by
  unfold TickBitmap.nextInitializedTickWithinOneWord TickBitmap.position
  rw [TickBitmap.compress_of_pos τ (by omega)]
  have hs0 : 0 < sp := by omega
  have e1 := Int.mul_ediv_add_emod τ sp
  have e2 := Int.emod_nonneg τ (ne_of_gt hs0)
  have e3 := Int.emod_lt_of_pos τ hs0
  have hc1 : -887273 ≤ τ / sp := by nlinarith
  have hc2 : τ / sp ≤ 887272 := by nlinarith
  cases lte
  · simp only [Bool.false_eq_true, ite_false]
    rw [wrapI24_of_bounds (x := τ / sp + 1) (by omega) (by omega)]
    have hw : bm ((τ / sp + 1) >>> 8) = bm' ((τ / sp + 1) >>> 8) := by
      apply h
      rw [Int.shiftRight_eq_div_pow]
      unfold InI
      norm_num only
      omega
    rw [hw]
  · simp only [ite_true]
    have hw : bm ((τ / sp) >>> 8) = bm' ((τ / sp) >>> 8) := by
      apply h
      rw [Int.shiftRight_eq_div_pow]
      unfold InI
      norm_num only
      omega
    rw [hw]

/-! ### The relation carried through the loop -/

/-- Two `Option`s end alike: both `some`, related; or both `none`. -/
def OptSim {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | some a, some b => R a b
  | none, none => True
  | _, _ => False

/-- Two `Outcome`s end alike. -/
def OutSim {α β : Type} (R : α → β → Prop) : Outcome α → Outcome β → Prop
  | .ok a, .ok b => R a b
  | .revert, .revert => True
  | .outOfFuel, .outOfFuel => True
  | _, _ => False

/-- The specification's credit of a model step record. -/
def StepRecord.credit' (e : StepRecord) : StepCredit := ⟨e.tick, Jaune.Nat.toU256 e.credit⟩

theorem OptSim.bind_same {α β γ : Type} {R : β → γ → Prop} (A : Option α) {f : α → Option β}
    {g : α → Option γ} (h : ∀ a, A = some a → OptSim R (f a) (g a)) :
    OptSim R (A.bind f) (A.bind g) := by
  cases A with
  | none => trivial
  | some a => exact h a rfl

theorem cross_mod {a b : Nat} {A B : Int} (ha : (a : Int) = A % 2 ^ 256)
    (hb : (b : Int) = B % 2 ^ 256) : (crossOutside a b : Int) = (A - B) % 2 ^ 256 := by
  unfold crossOutside subW
  rw [wrapU_emod]
  omega

/-- **The loop relation**: the specification's state `x` is the model's run `r` seen in storage. -/
structure RunSim (s : Pool K) (r : SwapRun) (x : SwapState) : Prop where
  remaining : x.remaining = r.remaining
  calculated : x.calculated = r.calculated
  sqrtPrice : x.sqrtPrice = r.sqrtPrice
  tick : x.tick = r.tick
  liquidity : x.liquidity = r.liquidity
  feeGrowth : (x.feeGrowth : Int) = r.feeGrowth % 2 ^ 256
  amountToProtocol : x.amountToProtocol = r.amountToProtocol
  gross : ∀ t, InI 24 t → (x.ticks t).liquidityGross = (r.ticks t).gross
  net : ∀ t, InI 24 t → (x.ticks t).liquidityNet = (r.ticks t).net
  outside : ∀ t, InI 24 t → ∀ i, ((x.ticks t).outside i : Int) = (r.ticks t).out i % 2 ^ 256
  credits : x.credits = r.steps.map StepRecord.credit'
  tick_lo : -887273 ≤ r.tick
  tick_hi : r.tick ≤ 887272
  grossKept : ∀ t, (r.ticks t).gross = (s.ticks t).gross

theorem swapStep_sim {s : Pool K} {v : PoolView} (wf : WellFormed s) (hV : ViewRefines v s)
    (q : SwapParams) (pf sf : Nat) {r : SwapRun} {x : SwapState} (hR : RunSim s r x) :
    OptSim (RunSim s) (swapStep s q pf sf r) (Blanc.CL.swapStep v q pf sf x) := by
  have hN := nextInit_congr (bm := v.bitmap) (bm' := s.bitmapWord) wf.spacing.1 wf.spacing.2
    hR.tick_lo hR.tick_hi hV.bitmap q.zeroForOne
  obtain ⟨rem, cal, sp, tk, liq, fg, atp, tks, cr⟩ := x
  obtain ⟨hrem, hcal, hsp, htk, hliq, hfg, hatp, hgross, hnet, hout, hcr, hlo, hhi, hkeep⟩ := hR
  dsimp only at hrem hcal hsp htk hliq hfg hatp hgross hnet hout hcr
  subst hrem hcal hsp htk hliq hatp hcr
  rcases hM : TickBitmap.nextInitializedTickWithinOneWord s.bitmapWord r.tick
    s.tickSpacing q.zeroForOne with ⟨tn, init⟩
  unfold swapStep Blanc.CL.swapStep
  dsimp only
  rw [hV.tickSpacing, hN, hM]
  dsimp only
  have hc : (if tn ≤ -887272 then -887272 else if 887272 ≤ tn then 887272 else tn)
    = clampTick tn := rfl
  rw [hc]
  have hTb : -887272 ≤ clampTick tn ∧ clampTick tn ≤ 887272 := by
    unfold clampTick; split_ifs <;> omega
  generalize clampTick tn = T at hTb ⊢
  have hTi : InI 24 T := by unfold InI; norm_num only; omega
  cases hP : getSqrtPriceAtTick T with
  | none => simp only [Option.bind_eq_bind, Option.bind_none]; trivial
  | some pNext =>
  simp only [Option.bind_eq_bind, Option.bind_some]
  cases hS : computeSwapStep r.sqrtPrice (getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit)
    r.liquidity r.remaining sf with
  | none => simp only [Option.bind_none]; trivial
  | some st =>
  simp only [Option.bind_some]
  unfold lpPart
  generalize protocolPart pf sf st.amountIn st.feeAmount = D
  rw [hnet T hTi]
  have hFG : (((if 0 < r.liquidity then addW fg (if 0 < r.liquidity then
      growthCredit (subW st.feeAmount D) r.liquidity else 0) else fg) : Nat) : Int)
      = (r.feeGrowth + ((if 0 < r.liquidity then growthCredit (subW st.feeAmount D) r.liquidity
        else 0 : Nat) : Int)) % 2 ^ 256 := by
    by_cases hL : 0 < r.liquidity
    · rw [if_pos hL, if_pos hL]
      unfold addW
      push_cast
      omega
    · rw [if_neg hL, if_neg hL, hfg, Nat.cast_zero, add_zero]
  generalize (if 0 < r.liquidity then addW fg (if 0 < r.liquidity then
      growthCredit (subW st.feeAmount D) r.liquidity else 0) else fg) = F at hFG ⊢
  generalize (if 0 < r.liquidity then growthCredit (subW st.feeAmount D) r.liquidity else 0) = G
    at hFG ⊢
  have g0 : ∀ zf : Bool, ((if zf = true then F else v.feeGrowthGlobal0 : Nat) : Int)
      = (if zf = true then r.feeGrowth + G else s.global0) % 2 ^ 256 := by
    have := hV.global 0
    unfold PoolView.feeGrowthGlobal Pool.global at this
    rw [if_pos rfl, if_pos rfl] at this
    intro zf; cases zf
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact this
    · rw [if_pos rfl, if_pos rfl]; exact hFG
  have g1 : ∀ zf : Bool, ((if zf = true then v.feeGrowthGlobal1 else F : Nat) : Int)
      = (if zf = true then s.global1 else r.feeGrowth + G) % 2 ^ 256 := by
    have := hV.global 1
    unfold PoolView.feeGrowthGlobal Pool.global at this
    rw [if_neg (by decide), if_neg (by decide)] at this
    intro zf; cases zf
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact hFG
    · rw [if_pos rfl, if_pos rfl]; exact this
  have o0 : ((tks T).feeGrowthOutside0 : Int) = (r.ticks T).out0 % 2 ^ 256 := by
    have := hout T hTi 0
    unfold TickInfo.outside Tick.out at this
    rw [if_pos rfl, if_pos rfl] at this
    exact this
  have o1 : ((tks T).feeGrowthOutside1 : Int) = (r.ticks T).out1 % 2 ^ 256 := by
    have := hout T hTi 1
    unfold TickInfo.outside Tick.out at this
    rw [if_neg (by decide), if_neg (by decide)] at this
    exact this
  have hreach : -887273 ≤ (if q.zeroForOne = true then wrapI 24 (T - 1) else T) ∧
      (if q.zeroForOne = true then wrapI 24 (T - 1) else T) ≤ 887272 := by
    split
    · rw [wrapI24_of_bounds (by omega) (by omega)]; omega
    · omega
  by_cases hpos : 0 < q.amountSpecified
  on_goal 1 =>
    simp only [if_pos hpos]
    refine OptSim.bind_same _ fun _ _ => OptSim.bind_same _ fun _ _ =>
      OptSim.bind_same _ fun _ _ => OptSim.bind_same _ fun _ _ => ?_
  on_goal 2 =>
    simp only [if_neg hpos]
    refine OptSim.bind_same _ fun _ _ => OptSim.bind_same _ fun _ _ =>
      OptSim.bind_same _ fun _ _ => ?_
  all_goals
    simp only [Option.pure_def, Option.bind_some]
    by_cases hc : st.sqrtPriceNext = pNext
    · simp only [if_pos hc]
      cases init
      · simp only [Bool.false_eq_true, ite_false, Option.pure_def, Option.bind_some, OptSim]
        exact ⟨rfl, rfl, rfl, rfl, rfl, hFG, rfl, hgross, hnet, hout, rfl, hreach.1, hreach.2,
          hkeep⟩
      · simp only [ite_true]
        refine OptSim.bind_same _ fun liq _ => ?_
        simp only [Option.pure_def, Option.bind_some, OptSim]
        refine ⟨rfl, rfl, rfl, rfl, rfl, hFG, rfl, fun t ht => ?_, fun t ht => ?_,
          fun t ht i => ?_, rfl, hreach.1, hreach.2, fun t => ?_⟩
        · dsimp only
          by_cases h : t = T
          · rw [h, if_pos rfl, Function.update_self]; exact hgross T hTi
          · rw [if_neg h, Function.update_of_ne h]; exact hgross t ht
        · dsimp only
          by_cases h : t = T
          · rw [h, if_pos rfl, Function.update_self]
          · rw [if_neg h, Function.update_of_ne h]; exact hnet t ht
        · dsimp only
          by_cases h : t = T
          · rw [h, if_pos rfl, Function.update_self]
            unfold TickInfo.outside Tick.out
            by_cases hi : i = 0
            · rw [if_pos hi, if_pos hi]; exact cross_mod (g0 _) o0
            · rw [if_neg hi, if_neg hi]; exact cross_mod (g1 _) o1
          · rw [if_neg h, Function.update_of_ne h]; exact hout t ht i
        · dsimp only
          by_cases h : t = T
          · rw [h, Function.update_self]; exact hkeep T
          · rw [Function.update_of_ne h]; exact hkeep t
    · simp only [if_neg hc]
      by_cases hm : st.sqrtPriceNext ≠ r.sqrtPrice
      · simp only [if_pos hm]
        refine OptSim.bind_same _ fun t ht => ?_
        have := getTickAtSqrtPrice_spec ht
        simp only [Option.pure_def, OptSim]
        exact ⟨rfl, rfl, rfl, rfl, rfl, hFG, rfl, hgross, hnet, hout, rfl, show -887273 ≤ t by omega, show t ≤ 887272 by omega,
          hkeep⟩
      · simp only [if_neg hm, Option.pure_def, OptSim]
        exact ⟨rfl, rfl, rfl, rfl, rfl, hFG, rfl, hgross, hnet, hout, rfl, hlo, hhi, hkeep⟩

/-! ### The loop and the swap -/

theorem swapLoop_sim {s : Pool K} {v : PoolView} (wf : WellFormed s) (hV : ViewRefines v s)
    (q : SwapParams) (pf sf : Nat) :
    ∀ (n : Nat) {r : SwapRun} {x : SwapState}, RunSim s r x →
      OutSim (RunSim s) (swapLoop s q pf sf n r) (Blanc.CL.swapLoop v q pf sf n x)
  | 0, r, x, hR => by
    unfold Blanc.CL.Model.swapLoop Blanc.CL.swapLoop
    rw [hR.remaining, hR.sqrtPrice]
    by_cases hc : r.remaining = 0 ∨ r.sqrtPrice = q.sqrtPriceLimit
    · rw [if_pos hc, if_pos hc]; exact hR
    · rw [if_neg hc, if_neg hc]; trivial
  | n + 1, r, x, hR => by
    unfold Blanc.CL.Model.swapLoop Blanc.CL.swapLoop
    rw [hR.remaining, hR.sqrtPrice]
    by_cases hc : r.remaining = 0 ∨ r.sqrtPrice = q.sqrtPriceLimit
    · rw [if_pos hc, if_pos hc]; exact hR
    · rw [if_neg hc, if_neg hc]
      have h := swapStep_sim wf hV q pf sf hR
      rcases h1 : swapStep s q pf sf r with _ | r' <;>
        rcases h2 : Blanc.CL.swapStep v q pf sf x with _ | x' <;> rw [h1, h2] at h
      · trivial
      · exact h.elim
      · exact h.elim
      · exact swapLoop_sim wf hV q pf sf n h

/-- The specification's final view refines the model's final pool. -/
theorem final_view {s : Pool K} {v : PoolView} (hV : ViewRefines v s) {r : SwapRun}
    {x : SwapState} (hR : RunSim s r x) (zf : Bool) :
    ViewRefines
      ⟨x.sqrtPrice, x.tick, s.protocolFee, s.lpFee, x.liquidity,
        if zf = true then x.feeGrowth else v.feeGrowthGlobal0,
        if zf = true then v.feeGrowthGlobal1 else x.feeGrowth, v.tickSpacing, v.bitmap, x.ticks⟩
      ⟨r.sqrtPrice, r.tick, s.protocolFee, s.lpFee, s.tickSpacing, r.liquidity,
        if zf = true then r.feeGrowth else s.global0, if zf = true then s.global1 else r.feeGrowth,
        r.ticks, s.live, s.pos⟩ := by
  refine ⟨hR.sqrtPrice, hR.tick, rfl, rfl, hV.tickSpacing, hR.liquidity, fun i => ?_, hR.gross,
    hR.net, hR.outside, fun w hw => ?_⟩
  · have h0 := hV.global 0
    have h1 := hV.global 1
    have hf := hR.feeGrowth
    unfold PoolView.feeGrowthGlobal Pool.global at h0 h1 ⊢
    rw [if_pos rfl, if_pos rfl] at h0
    rw [if_neg (by decide), if_neg (by decide)] at h1
    by_cases hi : i = 0
    · rw [if_pos hi, if_pos hi]
      cases zf
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact h0
      · rw [if_pos rfl, if_pos rfl]; exact hf
    · rw [if_neg hi, if_neg hi]
      cases zf
      · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact hf
      · rw [if_pos rfl, if_pos rfl]; exact h1
  · have e : Pool.bitmapWord (⟨r.sqrtPrice, r.tick, s.protocolFee, s.lpFee, s.tickSpacing,
        r.liquidity, if zf = true then r.feeGrowth else s.global0,
        if zf = true then s.global1 else r.feeGrowth, r.ticks, s.live, s.pos⟩ : Pool K)
        = s.bitmapWord := bitmapWord_congr rfl hR.grossKept
    show v.bitmap w = Pool.bitmapWord ⟨r.sqrtPrice, r.tick, s.protocolFee, s.lpFee, s.tickSpacing,
      r.liquidity, if zf = true then r.feeGrowth else s.global0,
      if zf = true then s.global1 else r.feeGrowth, r.ticks, s.live, s.pos⟩ w
    rw [e]
    exact hV.bitmap w hw

/-- What corresponds between a returning model swap and a returning specification swap. -/
structure SwapCorr (q : SwapParams) (o : SwapOut K) (res : SwapResult) : Prop where
  view : ViewRefines res.view o.pool
  delta : res.delta = o.delta
  swapFee : res.swapFee = o.swapFee
  credits : res.credits = o.steps.map StepRecord.credit'
  charge : o.charge = ⟨-res.delta.1, -res.delta.2,
    if q.zeroForOne then res.amountToProtocol else 0,
    if q.zeroForOne then 0 else res.amountToProtocol⟩

theorem swapWith_sim {s : Pool K} {v : PoolView} (wf : WellFormed s) (hV : ViewRefines v s)
    (fuel : Nat) (q : SwapParams) :
    OutSim (SwapCorr q) (Blanc.CL.Model.swapWith fuel s q) (Blanc.CL.swapWith fuel v q) := by
  unfold Blanc.CL.Model.swapWith Blanc.CL.swapWith
  rw [hV.protocolFee, hV.lpFee, hV.sqrtPrice]
  rcases hF : swapFees s.protocolFee q.zeroForOne s.lpFee q.lpFeeOverride with _ | ⟨pf, lp, sf⟩
  · trivial
  dsimp only
  by_cases h1 : maxSwapFee ≤ sf ∧ 0 < q.amountSpecified
  · rw [if_pos h1, if_pos h1]; trivial
  rw [if_neg h1, if_neg h1]
  by_cases h2 : q.amountSpecified = 0
  · rw [if_pos h2, if_pos h2]
    exact ⟨hV, rfl, rfl, rfl, by cases q.zeroForOne <;> rfl⟩
  rw [if_neg h2, if_neg h2]
  by_cases h3 : q.zeroForOne = true ∧ (s.sqrtPrice ≤ q.sqrtPriceLimit ∨ q.sqrtPriceLimit ≤ minSqrtPrice)
  · rw [if_pos h3, if_pos h3]; trivial
  rw [if_neg h3, if_neg h3]
  by_cases h4 : (!q.zeroForOne) = true ∧
      (q.sqrtPriceLimit ≤ s.sqrtPrice ∨ maxSqrtPrice ≤ q.sqrtPriceLimit)
  · rw [if_pos h4, if_pos h4]; trivial
  rw [if_neg h4, if_neg h4]
  have hR0 : RunSim s ⟨q.amountSpecified, 0, s.sqrtPrice, s.tick, s.liquidity,
      if q.zeroForOne = true then s.global0 else s.global1, 0, s.ticks, []⟩
      ⟨q.amountSpecified, 0, s.sqrtPrice, v.tick, v.liquidity,
      if q.zeroForOne = true then v.feeGrowthGlobal0 else v.feeGrowthGlobal1, 0, v.ticks, []⟩ := by
    refine ⟨rfl, rfl, rfl, hV.tick, hV.liquidity, ?_, rfl, hV.gross, hV.net, hV.outside, rfl,
      by have := wf.tickRange; dsimp only; omega, by have := wf.tickRange; dsimp only; omega,
      fun _ => rfl⟩
    have h0 := hV.global 0
    have h1 := hV.global 1
    unfold PoolView.feeGrowthGlobal Pool.global at h0 h1
    rw [if_pos rfl, if_pos rfl] at h0
    rw [if_neg (by decide), if_neg (by decide)] at h1
    dsimp only
    cases q.zeroForOne
    · rw [if_neg Bool.false_ne_true, if_neg Bool.false_ne_true]; exact h1
    · rw [if_pos rfl, if_pos rfl]; exact h0
  have hL := swapLoop_sim wf hV q pf sf fuel hR0
  generalize swapLoop s q pf sf fuel _ = A at hL ⊢
  generalize Blanc.CL.swapLoop v q pf sf fuel _ = B at hL ⊢
  cases A <;> cases B <;> try (first | trivial | exact hL.elim)
  rename_i r x
  dsimp only
  have hR : RunSim s r x := hL
  rw [hR.calculated, hR.remaining]
  have fin := final_view hV hR q.zeroForOne
  rcases ha : toInt128 r.calculated with _ | a <;>
    rcases hb : toInt128 (wrapI 256 (q.amountSpecified - r.remaining)) with _ | b <;>
    by_cases hz : (q.zeroForOne != decide (q.amountSpecified < 0)) = true <;>
    simp only [hz, ite_true, ite_false, Bool.false_eq_true] <;> try trivial
  all_goals
    refine ⟨fin, rfl, rfl, ?_, ?_⟩
    · show x.credits.reverse = r.steps.reverse.map StepRecord.credit'
      rw [hR.credits, List.map_reverse]
    · show _ = (⟨_, _, if q.zeroForOne = true then x.amountToProtocol else 0,
        if q.zeroForOne = true then 0 else x.amountToProtocol⟩ : Charge)
      rw [hR.amountToProtocol]

/-! ### What the simulation gives -/

/-- The model's image refines the model in the view. -/
theorem toView_refines (s : Pool K) : ViewRefines s.toView s := s.store_refines.view

/-- **The model's swap never runs out of fuel** under the invariant, for an `int256` amount:
the specification's swap on the model's own image does not (`Blanc.CL.swap_ne_outOfFuel`), and
the two end alike. -/
theorem swap_ne_outOfFuel {s : Pool K} (I : Inv s) {q : SwapParams}
    (ha1 : -2 ^ 255 ≤ q.amountSpecified) (ha2 : q.amountSpecified < 2 ^ 255) :
    Blanc.CL.Model.swap s q ≠ .outOfFuel := by
  have hspec : Blanc.CL.swap s.toView q ≠ .outOfFuel :=
    Blanc.CL.swap_ne_outOfFuel (v := s.toView) I.1.spacing.1 I.1.spacing.2
      (by have := I.1.tickRange; show -887273 ≤ s.tick; omega)
      (by have := I.1.tickRange; show s.tick ≤ 887272; omega) ha1 ha2
      (fun _ _ _ hf => (swapFees_bounds I.2.1 I.2.2.1 I.2.2.2 hf).2.2)
  have hsim := swapWith_sim I.1 (toView_refines s) swapFuel q
  intro e
  unfold Blanc.CL.Model.swap at e
  unfold Blanc.CL.swap at hspec
  rw [e] at hsim
  revert hsim hspec
  cases Blanc.CL.swapWith swapFuel s.toView q
  · intro _ h; exact h
  · intro _ h; exact h
  · intro h _; exact absurd rfl h

/-- **What `PoolOp.run` says of a swap, through the specification.** For storage `st` that
refines a pool `s` satisfying the invariant, and an `int256` amount: if the specification's swap
on the stored words returns `res`, the model's swap returns an `o` corresponding to it
(`SwapCorr`: the same delta, fee and credits, the charge the negated delta with the protocol's
amount on the input side, and the specification's final view refining the model's final pool),
the operation returns `(o.pool, o.charge)`, and the law holds for it with the invariant kept;
the operation reverts exactly when the specification's swap reverts; and neither runs out of
fuel. -/
theorem run_swap {st : Store K} {s : Pool K} (I : Inv s) (R : Refines st s) {q : SwapParams}
    (ha1 : -2 ^ 255 ≤ q.amountSpecified) (ha2 : q.amountSpecified < 2 ^ 255) :
    (∀ res, Blanc.CL.swap st.view q = .ok res →
      ∃ o : SwapOut K, Blanc.CL.Model.swap s q = .ok o ∧ SwapCorr q o res ∧
        PoolOp.run s (.swap q) = some (o.pool, o.charge) ∧ Inv o.pool ∧
        ∀ i, o.pool.potential i + o.charge.protocol i ≤ s.potential i + o.charge.amount i) ∧
    (PoolOp.run s (.swap q) = none ↔ Blanc.CL.swap st.view q = .revert) ∧
    Blanc.CL.swap st.view q ≠ .outOfFuel := by
  have hsim := swapWith_sim I.1 R.view swapFuel q
  have hnf := swap_ne_outOfFuel I ha1 ha2
  unfold Blanc.CL.Model.swap at hnf
  unfold Blanc.CL.swap Blanc.CL.Model.swap
  have hrun : PoolOp.run s (.swap q) = match Blanc.CL.Model.swapWith swapFuel s q with
      | Outcome.ok o => some (o.pool, o.charge)
      | _ => none := rfl
  have hlaw : ∀ o, Blanc.CL.Model.swapWith swapFuel s q = .ok o → Inv o.pool ∧
      ∀ i, o.pool.potential i + o.charge.protocol i ≤ s.potential i + o.charge.amount i := by
    intro o ho
    have h : PoolOp.run s (.swap q) = some (o.pool, o.charge) := by rw [hrun, ho]
    exact poolOp_law (op := .swap q) I ⟨ha1, ha2⟩ h
  rw [hrun]
  revert hsim hnf hlaw
  cases Blanc.CL.Model.swapWith swapFuel s q <;> cases Blanc.CL.swapWith swapFuel st.view q <;>
    intro hsim hnf hlaw
  case ok.ok o res =>
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · intro res' e
      cases e
      exact ⟨o, rfl, hsim, rfl, hlaw o rfl⟩
    · intro e; cases e
    · intro e; cases e
    · intro e; cases e
  case revert.revert =>
    refine ⟨?_, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
    · intro res e; cases e
    · intro e; cases e
  all_goals first
    | exact False.elim hsim
    | exact absurd rfl hnf

end Blanc.CL.Model
