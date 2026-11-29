import Blanc.Lift.UniswapV4.PoolManager.SwapEntryState
import Blanc.CL.Model.SwapSim

/-!
# The specification's swap depends on the view only through the words it reads

`Blanc.CL.swap` takes a whole `PoolView`, but a run reads the bitmap only at the word each step
searches (`stepWordPos`) and a tick record only at a crossing (`stepTickNext` under
`CrossingIteration`). Two views that agree on the scalar words, on every searched bitmap word and
on a set `D` of ticks that contains every crossed tick therefore end alike: both return, with the
same delta, protocol amount, fee and credits and with final views that agree on the scalar words
and on `D` and keep their own records outside `D`; or both revert; or both run out of fuel.

The segment rule for `swap` uses this with the raw stored view (what the bytecode computes on)
and the view masked to the hashed preimages (what the ghost refines): the walk lists every
searched word's and every crossed tick's preimage in the segment.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Blanc.CL

/-- The loop state with another tick table. -/
def retick (s : SwapState) (τ : Int → TickInfo) : SwapState := { s with ticks := τ }

/-- **Two loop states agree off the tick table**, and their tables agree on `D`; outside `D`
each still holds its own view's records. -/
def TicksAgree (D : Int → Prop) (v v' : PoolView) (s s' : SwapState) : Prop :=
  ∃ τ, s' = retick s τ ∧ (∀ t, D t → τ t = s.ticks t) ∧
    ∀ t, ¬ D t → s.ticks t = v.ticks t ∧ τ t = v'.ticks t

/-- One step on two views that agree on the step's bitmap word, on the scalar words a step reads,
and on the crossed tick. -/
theorem swapStep_congr_reads {D : Int → Prop} {v v' : PoolView} {q : SwapParams} {pf sf : Nat}
    {s s' : SwapState} (spacing : v'.tickSpacing = v.tickSpacing)
    (g0 : v'.feeGrowthGlobal0 = v.feeGrowthGlobal0) (g1 : v'.feeGrowthGlobal1 = v.feeGrowthGlobal1)
    (word : v'.bitmap (stepWordPos v q s) = v.bitmap (stepWordPos v q s))
    (tick : StepCrosses v q sf s → D (stepTickNext v q s))
    (rel : TicksAgree D v v' s s') :
    Model.OptSim (TicksAgree D v v') (swapStep v q pf sf s) (swapStep v' q pf sf s') := by
  obtain ⟨τ, rfl, inside, outside⟩ := rel
  have search : TickBitmap.nextInitializedTickWithinOneWord v'.bitmap s.tick v'.tickSpacing q.zeroForOne =
      TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing q.zeroForOne := by
    rw [spacing]
    exact nextInit_congr word
  have next : stepTickNext v' q (retick s τ) = stepTickNext v q s := by
    unfold stepTickNext retick
    dsimp only
    rw [search]
  have init : stepInit v' q (retick s τ) = stepInit v q s := by
    unfold stepInit retick
    dsimp only
    rw [search]
  rw [swapStep_split, swapStep_split, next, init]
  rcases hp : TickMath.getSqrtPriceAtTick (stepTickNext v q s) with _ | pNext
  · trivial
  change Model.OptSim _
    ((SwapMath.computeSwapStep s.sqrtPrice (SwapMath.getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit)
      s.liquidity s.remaining sf).bind _)
    ((SwapMath.computeSwapStep s.sqrtPrice (SwapMath.getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit)
      s.liquidity s.remaining sf).bind _)
  rcases hr : SwapMath.computeSwapStep s.sqrtPrice (SwapMath.getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit)
      s.liquidity s.remaining sf with _ | r
  · trivial
  change Model.OptSim _ ((stepAmounts q r s).bind _) ((stepAmounts q r s).bind _)
  rcases stepAmounts q r s with _ | rc
  · trivial
  change Model.OptSim _ (stepTail v q.zeroForOne (stepTickNext v q s) (stepInit v q s) pNext s.sqrtPrice
      (stepBase pf sf s r rc))
    (stepTail v' q.zeroForOne (stepTickNext v q s) (stepInit v q s) pNext s.sqrtPrice
      (retick (stepBase pf sf s r rc) τ))
  generalize hb : stepBase pf sf s r rc = base
  have baseTicks : base.ticks = s.ticks := by rw [← hb]; rfl
  have basePrice : base.sqrtPrice = r.sqrtPriceNext := by rw [← hb]; rfl
  obtain ⟨rem, cal, price, tk, liq, growth, proto, table, credits⟩ := base
  dsimp only at baseTicks basePrice
  subst baseTicks
  unfold stepTail retick
  dsimp only
  by_cases reach : price = pNext
  · rw [ite_eq_left reach, ite_eq_left reach]
    cases hi : stepInit v q s
    · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      exact ⟨τ, rfl, inside, outside⟩
    · have inD : D (stepTickNext v q s) := tick ⟨hi, pNext, r, hp, hr, basePrice.symm.trans reach⟩
      have same : τ (stepTickNext v q s) = s.ticks (stepTickNext v q s) := inside _ inD
      rw [ite_eq_left rfl, ite_eq_left rfl, g0, g1, same]
      rcases LiquidityMath.addDelta liq
          (if q.zeroForOne = true then wrapI 128 (-(s.ticks (stepTickNext v q s)).liquidityNet)
            else (s.ticks (stepTickNext v q s)).liquidityNet) with _ | liq'
      · trivial
      · refine ⟨fun t => if t = stepTickNext v q s then _ else τ t, rfl, fun t dt => ?_, fun t nt => ?_⟩
        · dsimp only
          by_cases here : t = stepTickNext v q s
          · rw [ite_eq_left here, ite_eq_left here]
          · rw [ite_eq_right here, ite_eq_right here]
            exact inside t dt
        · have ne : t ≠ stepTickNext v q s := fun e => nt (e ▸ inD)
          dsimp only
          rw [ite_eq_right ne, ite_eq_right ne]
          exact outside t nt
  · rw [ite_eq_right reach, ite_eq_right reach]
    by_cases moved : price ≠ s.sqrtPrice
    · rw [ite_eq_left moved, ite_eq_left moved]
      rcases TickMath.getTickAtSqrtPrice price with _ | t
      · trivial
      · exact ⟨τ, rfl, inside, outside⟩
    · rw [ite_eq_right moved, ite_eq_right moved]
      exact ⟨τ, rfl, inside, outside⟩

/-- The loop on two views that agree on every word its run reads. -/
theorem swapLoop_congr_reads {D : Int → Prop} {v v' : PoolView} {q : SwapParams} {pf sf : Nat}
    (spacing : v'.tickSpacing = v.tickSpacing)
    (g0 : v'.feeGrowthGlobal0 = v.feeGrowthGlobal0) (g1 : v'.feeGrowthGlobal1 = v.feeGrowthGlobal1)
    (fuel : Nat) {s s' : SwapState}
    (reads : ∀ st, LoopReach v q pf sf s st →
      (¬ (st.remaining = 0 ∨ st.sqrtPrice = q.sqrtPriceLimit) →
        v'.bitmap (stepWordPos v q st) = v.bitmap (stepWordPos v q st)) ∧
      (CrossingIteration v q sf st → D (stepTickNext v q st)))
    (rel : TicksAgree D v v' s s') :
    Model.OutSim (TicksAgree D v v') (Blanc.CL.swapLoop v q pf sf fuel s) (Blanc.CL.swapLoop v' q pf sf fuel s') := by
  induction fuel generalizing s s' with
  | zero =>
    obtain ⟨τ, rfl, inside, outside⟩ := rel
    unfold Blanc.CL.swapLoop
    change Model.OutSim _ (if s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit then _ else _)
      (if s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit then _ else _)
    by_cases stop : s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit
    · rw [ite_eq_left stop, ite_eq_left stop]
      exact ⟨τ, rfl, inside, outside⟩
    · rw [ite_eq_right stop, ite_eq_right stop]
      trivial
  | succ n ih =>
    have stopEq : (s'.remaining = 0 ∨ s'.sqrtPrice = q.sqrtPriceLimit) ↔
        (s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit) := by
      obtain ⟨τ, rfl, -, -⟩ := rel
      exact Iff.rfl
    unfold Blanc.CL.swapLoop
    by_cases stop : s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit
    · rw [ite_eq_left stop, ite_eq_left (stopEq.mpr stop)]
      exact rel
    · rw [ite_eq_right stop, ite_eq_right (fun h => stop (stopEq.mp h))]
      obtain ⟨word, cross⟩ := reads s (.refl s)
      have step := swapStep_congr_reads (pf := pf) spacing g0 g1 (word stop) (fun c => cross ⟨stop, c⟩) rel
      rcases h1 : swapStep v q pf sf s with _ | s1 <;> rcases h2 : swapStep v' q pf sf s' with _ | s2 <;>
        rw [h1, h2] at step
      · trivial
      · exact step.elim
      · exact step.elim
      · exact ih (fun st reach => reads st (.step stop h1 reach)) step

/-- **What two returning swaps on such views share.** The second result is the first with the
second view's bitmap and a tick table that agrees with the first's on `D` and is the second
view's own outside `D`, where the first's is the first view's own. -/
def SwapAgree (D : Int → Prop) (v v' : PoolView) (res res' : SwapResult) : Prop :=
  ∃ τ, res' = ⟨{ res.view with bitmap := v'.bitmap, ticks := τ }, res.delta, res.amountToProtocol,
      res.swapFee, res.credits⟩ ∧
    (∀ t, D t → τ t = res.view.ticks t) ∧ ∀ t, ¬ D t → res.view.ticks t = v.ticks t ∧ τ t = v'.ticks t

/-- **The swap reads the view only at its run's words.** Two views that agree on the scalar
words, on the ticks of `D`, on every bitmap word a step of the first's run searches and whose
crossed ticks all lie in `D`, end alike for every fuel. -/
theorem swapWith_congr_reads {D : Int → Prop} {v v' : PoolView} {q : SwapParams}
    (price : v'.sqrtPrice = v.sqrtPrice) (tick : v'.tick = v.tick)
    (protocol : v'.protocolFee = v.protocolFee) (lp : v'.lpFee = v.lpFee)
    (liquidity : v'.liquidity = v.liquidity)
    (g0 : v'.feeGrowthGlobal0 = v.feeGrowthGlobal0) (g1 : v'.feeGrowthGlobal1 = v.feeGrowthGlobal1)
    (spacing : v'.tickSpacing = v.tickSpacing) (ticks : ∀ t, D t → v'.ticks t = v.ticks t)
    (reads : ∀ pf lpFee sf, swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride = some (pf, lpFee, sf) →
      ∀ st, LoopReach v q pf sf (swapInitialState v q) st →
        (¬ (st.remaining = 0 ∨ st.sqrtPrice = q.sqrtPriceLimit) →
          v'.bitmap (stepWordPos v q st) = v.bitmap (stepWordPos v q st)) ∧
        (CrossingIteration v q sf st → D (stepTickNext v q st)))
    (fuel : Nat) :
    Model.OutSim (SwapAgree D v v') (Blanc.CL.swapWith fuel v q) (Blanc.CL.swapWith fuel v' q) := by
  obtain ⟨p, t, pf, lf, l, a0, a1, sp, bm, tk⟩ := v
  obtain ⟨p', t', pf', lf', l', a0', a1', sp', bm', tk'⟩ := v'
  dsimp only at price tick protocol lp liquidity g0 g1 spacing ticks reads
  subst price tick protocol lp liquidity g0 g1 spacing
  unfold Blanc.CL.swapWith
  dsimp only
  rcases hf : swapFees pf' q.zeroForOne lf' q.lpFeeOverride with _ | ⟨pfee, lpFee, sf⟩
  · trivial
  dsimp only
  by_cases h1 : SwapMath.maxSwapFee ≤ sf ∧ 0 < q.amountSpecified
  · rw [ite_eq_left h1, ite_eq_left h1]; trivial
  rw [ite_eq_right h1, ite_eq_right h1]
  by_cases h2 : q.amountSpecified = 0
  · rw [ite_eq_left h2, ite_eq_left h2]
    exact ⟨tk', rfl, ticks, fun _ _ => ⟨rfl, rfl⟩⟩
  rw [ite_eq_right h2, ite_eq_right h2]
  by_cases h3 : q.zeroForOne = true ∧ (p' ≤ q.sqrtPriceLimit ∨ q.sqrtPriceLimit ≤ TickMath.minSqrtPrice)
  · rw [ite_eq_left h3, ite_eq_left h3]; trivial
  rw [ite_eq_right h3, ite_eq_right h3]
  by_cases h4 : (!q.zeroForOne) = true ∧ (q.sqrtPriceLimit ≤ p' ∨ TickMath.maxSqrtPrice ≤ q.sqrtPriceLimit)
  · rw [ite_eq_left h4, ite_eq_left h4]; trivial
  rw [ite_eq_right h4, ite_eq_right h4]
  have loop := swapLoop_congr_reads (D := D) (v := ⟨p', t', pf', lf', l', a0', a1', sp', bm, tk⟩)
    (v' := ⟨p', t', pf', lf', l', a0', a1', sp', bm', tk'⟩) (q := q) (pf := pfee) (sf := sf) rfl rfl rfl fuel
    (s := swapInitialState ⟨p', t', pf', lf', l', a0', a1', sp', bm, tk⟩ q)
    (s' := swapInitialState ⟨p', t', pf', lf', l', a0', a1', sp', bm', tk'⟩ q)
    (reads pfee lpFee sf hf) ⟨tk', rfl, ticks, fun _ _ => ⟨rfl, rfl⟩⟩
  change Model.OutSim _
    (match Blanc.CL.swapLoop _ q pfee sf fuel (swapInitialState ⟨p', t', pf', lf', l', a0', a1', sp', bm, tk⟩ q) with
      | .revert => _ | .outOfFuel => _ | .ok s => _)
    (match Blanc.CL.swapLoop _ q pfee sf fuel (swapInitialState ⟨p', t', pf', lf', l', a0', a1', sp', bm', tk'⟩ q) with
      | .revert => _ | .outOfFuel => _ | .ok s => _)
  revert loop
  generalize Blanc.CL.swapLoop _ q pfee sf fuel (swapInitialState ⟨p', t', pf', lf', l', a0', a1', sp', bm, tk⟩ q) = A
  generalize Blanc.CL.swapLoop _ q pfee sf fuel (swapInitialState ⟨p', t', pf', lf', l', a0', a1', sp', bm', tk'⟩ q) = B
  intro loop
  cases A <;> cases B <;> try trivial
  rename_i s s'
  obtain ⟨τ, rfl, inside, outside⟩ : TicksAgree D _ _ s s' := loop
  dsimp only [retick]
  rcases ha : toInt128 s.calculated with _ | a <;>
    rcases hb : toInt128 (wrapI 256 (q.amountSpecified - s.remaining)) with _ | b <;>
    by_cases hz : (q.zeroForOne != decide (q.amountSpecified < 0)) = true <;>
    simp only [hz, ite_true, ite_false, Bool.false_eq_true] <;> try trivial
  all_goals exact ⟨τ, rfl, inside, outside⟩

/-! ### The ghost's step

The model's swap simulates the specification's on a view that refines the model
(`Blanc.CL.Model.run_swap`). The bytecode computes on the raw stored view, the ghost refines the
masked one; the congruence above carries the bytecode's result to the masked view, and the
masked store after the swap then refines the model's pool after its swap. -/

/-- The specification's swap keeps the words it does not compute: both fees, the spacing and the
bitmap. -/
theorem swapWith_view_kept {fuel : Nat} {v : PoolView} {q : SwapParams} {res : SwapResult}
    (h : Blanc.CL.swapWith fuel v q = .ok res) :
    res.view.protocolFee = v.protocolFee ∧ res.view.lpFee = v.lpFee ∧
      res.view.tickSpacing = v.tickSpacing ∧ res.view.bitmap = v.bitmap := by
  unfold Blanc.CL.swapWith at h
  rcases hf : swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride with _ | ⟨pfee, lpFee, sf⟩
  · rw [hf] at h; cases h
  rw [hf] at h
  dsimp only at h
  by_cases h1 : SwapMath.maxSwapFee ≤ sf ∧ 0 < q.amountSpecified
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : q.amountSpecified = 0
  · rw [ite_eq_left h2] at h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  rw [ite_eq_right h2] at h
  by_cases h3 : q.zeroForOne = true ∧ (v.sqrtPrice ≤ q.sqrtPriceLimit ∨ q.sqrtPriceLimit ≤ TickMath.minSqrtPrice)
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : (!q.zeroForOne) = true ∧ (q.sqrtPriceLimit ≤ v.sqrtPrice ∨ TickMath.maxSqrtPrice ≤ q.sqrtPriceLimit)
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  revert h
  generalize Blanc.CL.swapLoop v q pfee sf fuel _ = A
  cases A with
  | revert => intro h; cases h
  | outOfFuel => intro h; cases h
  | ok s =>
    dsimp only
    rcases toInt128 s.calculated with _ | a <;>
      rcases toInt128 (wrapI 256 (q.amountSpecified - s.remaining)) with _ | b <;>
      by_cases hz : (q.zeroForOne != decide (q.amountSpecified < 0)) = true <;>
      simp only [hz, ite_true, ite_false, Bool.false_eq_true] <;>
      intro h <;> first | (cases h; exact ⟨rfl, rfl, rfl, rfl⟩) | cases h

/-- **The charge of a returning swap**, as the model names it: the negated delta, and the protocol's
amount on the side paid in. -/
def swapCharge (q : SwapParams) (res : SwapResult) : Model.Charge :=
  ⟨-res.delta.1, -res.delta.2, if q.zeroForOne then res.amountToProtocol else 0,
    if q.zeroForOne then 0 else res.amountToProtocol⟩

variable {K : Type} [Model.PositionKey K] [DecidableEq K]

omit [Model.PositionKey K] [DecidableEq K] in
/-- The model's swap keeps the positions. -/
theorem modelSwapWith_pos {fuel : Nat} {s : Model.Pool K} {q : SwapParams} {o : Model.SwapOut K}
    (h : Model.swapWith fuel s q = .ok o) : o.pool.pos = s.pos := by
  unfold Model.swapWith at h
  rcases hf : swapFees s.protocolFee q.zeroForOne s.lpFee q.lpFeeOverride with _ | ⟨pfee, lpFee, sf⟩
  · rw [hf] at h; cases h
  rw [hf] at h
  dsimp only at h
  by_cases h1 : SwapMath.maxSwapFee ≤ sf ∧ 0 < q.amountSpecified
  · rw [ite_eq_left h1] at h; cases h
  rw [ite_eq_right h1] at h
  by_cases h2 : q.amountSpecified = 0
  · rw [ite_eq_left h2] at h
    cases h
    rfl
  rw [ite_eq_right h2] at h
  by_cases h3 : q.zeroForOne = true ∧ (s.sqrtPrice ≤ q.sqrtPriceLimit ∨ q.sqrtPriceLimit ≤ TickMath.minSqrtPrice)
  · rw [ite_eq_left h3] at h; cases h
  rw [ite_eq_right h3] at h
  by_cases h4 : (!q.zeroForOne) = true ∧ (q.sqrtPriceLimit ≤ s.sqrtPrice ∨ TickMath.maxSqrtPrice ≤ q.sqrtPriceLimit)
  · rw [ite_eq_left h4] at h; cases h
  rw [ite_eq_right h4] at h
  revert h
  generalize Model.swapLoop s q pfee sf fuel _ = A
  cases A with
  | revert => intro h; cases h
  | outOfFuel => intro h; cases h
  | ok r =>
    dsimp only
    rcases toInt128 r.calculated with _ | a <;>
      rcases toInt128 (wrapI 256 (q.amountSpecified - r.remaining)) with _ | b <;>
      by_cases hz : (q.zeroForOne != decide (q.amountSpecified < 0)) = true <;>
      simp only [hz, ite_true, ite_false, Bool.false_eq_true] <;>
      intro h <;> first | (cases h; rfl) | cases h

/-- **The ghost's step across a swap.** A store `st` refines a model pool `s` that keeps the
invariant; `v` is a view that agrees with `st.view` on the scalar words and on the ticks of `D`,
on every bitmap word the swap on `v` searches, and every tick that swap crosses is in `D`. If the
specification's swap on `v` returns `res`, the model's swap returns too, with the invariant, the
law, and the charge `res` names; and any store `st'` that holds `res`'s scalar words and its
records on `D`, and `st`'s fees, spacing, bitmap, records outside `D` and positions, refines the
model's pool after the swap. -/
theorem swap_refines_step {st st' : Model.Store K} {s : Model.Pool K} {v : PoolView} {q : SwapParams}
    {D : Int → Prop} {res : SwapResult} (I : Model.Inv s) (R : Model.Refines st s)
    (lo : -2 ^ 255 ≤ q.amountSpecified) (hi : q.amountSpecified < 2 ^ 255)
    (price : st.view.sqrtPrice = v.sqrtPrice) (tick : st.view.tick = v.tick)
    (protocol : st.view.protocolFee = v.protocolFee) (lp : st.view.lpFee = v.lpFee)
    (liquidity : st.view.liquidity = v.liquidity)
    (g0 : st.view.feeGrowthGlobal0 = v.feeGrowthGlobal0) (g1 : st.view.feeGrowthGlobal1 = v.feeGrowthGlobal1)
    (spacing : st.view.tickSpacing = v.tickSpacing) (ticks : ∀ t, D t → st.view.ticks t = v.ticks t)
    (reads : ∀ pf lpFee sf, swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride = some (pf, lpFee, sf) →
      ∀ x, LoopReach v q pf sf (swapInitialState v q) x →
        (¬ (x.remaining = 0 ∨ x.sqrtPrice = q.sqrtPriceLimit) →
          st.view.bitmap (stepWordPos v q x) = v.bitmap (stepWordPos v q x)) ∧
        (CrossingIteration v q sf x → D (stepTickNext v q x)))
    (swapped : Blanc.CL.swap v q = .ok res)
    (price' : st'.view.sqrtPrice = res.view.sqrtPrice) (tick' : st'.view.tick = res.view.tick)
    (liquidity' : st'.view.liquidity = res.view.liquidity)
    (g0' : st'.view.feeGrowthGlobal0 = res.view.feeGrowthGlobal0)
    (g1' : st'.view.feeGrowthGlobal1 = res.view.feeGrowthGlobal1)
    (protocol' : st'.view.protocolFee = st.view.protocolFee) (lp' : st'.view.lpFee = st.view.lpFee)
    (spacing' : st'.view.tickSpacing = st.view.tickSpacing)
    (bitmap' : ∀ w, InI 16 w → st'.view.bitmap w = st.view.bitmap w)
    (inside' : ∀ t, InI 24 t → D t → st'.view.ticks t = res.view.ticks t)
    (outside' : ∀ t, InI 24 t → ¬ D t → st'.view.ticks t = st.view.ticks t)
    (positions' : st'.positions = st.positions) :
    ∃ o : Model.SwapOut K, Model.swap s q = .ok o ∧ Model.Inv o.pool ∧ Model.Refines st' o.pool ∧
      o.charge = swapCharge q res ∧
      ∀ i, o.pool.potential i + o.charge.protocol i ≤ s.potential i + o.charge.amount i := by
  have sim := swapWith_congr_reads (D := D) (v := v) (v' := st.view) (q := q) price tick protocol lp
    liquidity g0 g1 spacing ticks reads swapFuel
  have raw : Blanc.CL.swapWith swapFuel v q = .ok res := swapped
  rw [raw] at sim
  rcases masked : Blanc.CL.swapWith swapFuel st.view q with res' | _ | _ <;> rw [masked] at sim
  · obtain ⟨τ, eq, inside, outside⟩ := sim
    obtain ⟨o, model, corr, -, inv, law⟩ := (Model.run_swap I R lo hi).1 res' masked
    obtain ⟨keptProtocol, keptLp, keptSpacing, keptBitmap⟩ := swapWith_view_kept masked
    have pos : o.pool.pos = s.pos := modelSwapWith_pos model
    have V := corr.view
    have charge := corr.charge
    subst eq
    dsimp only at V charge keptProtocol keptLp keptSpacing keptBitmap
    have table : ∀ t, InI 24 t → st'.view.ticks t = τ t := fun t width => by
      by_cases d : D t
      · exact (inside' t width d).trans (inside t d).symm
      · exact (outside' t width d).trans (outside t d).2.symm
    refine ⟨o, model, inv, ?_, charge, law⟩
    exact
      { sqrtPrice := price'.trans V.sqrtPrice
        tick := tick'.trans V.tick
        protocolFee := (protocol'.trans keptProtocol.symm).trans V.protocolFee
        lpFee := (lp'.trans keptLp.symm).trans V.lpFee
        tickSpacing := (spacing'.trans keptSpacing.symm).trans V.tickSpacing
        liquidity := liquidity'.trans V.liquidity
        global := fun i => by
          have e : st'.view.feeGrowthGlobal i =
              PoolView.feeGrowthGlobal { res.view with bitmap := st.view.bitmap, ticks := τ } i := by
            unfold PoolView.feeGrowthGlobal
            rw [g0', g1']
          rw [e]
          exact V.global i
        gross := fun t width => by rw [table t width]; exact V.gross t width
        net := fun t width => by rw [table t width]; exact V.net t width
        outside := fun t width i => by rw [table t width]; exact V.outside t width i
        bitmap := fun w width => (bitmap' w width).trans (V.bitmap w width)
        posLiquidity := fun k => by rw [positions', pos]; exact R.posLiquidity k
        posLast := fun k i => by rw [positions', pos]; exact R.posLast k i }
  · exact sim.elim
  · exact sim.elim

end Blanc.Lift.UniswapV4.PoolManager
