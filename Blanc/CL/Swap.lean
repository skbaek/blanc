import Blanc.CL.SwapMath
import Blanc.CL.FeeGrowth
import Blanc.CL.TickBitmap

/-!
# `Pool.swap` and its step credits (v4-core `v4.0.0`)

The loop of `Pool.swap` over a plain view of a pool's stored words (`PoolView`), step by step as
the contract runs it, with the reverts and the `unchecked` wraps of its source:

1. the fees in force (`swapFees`): the before-callback's LP-fee override when flagged, the
   protocol fee of the direction, their combination `swapFee`; an exact output with
   `swapFee ≥ 100%` reverts; an amount of zero returns at once with **no steps**;
2. each step: the next initialised tick within one bitmap word, clamped to `[MIN_TICK,
   MAX_TICK]`; its price; the target (`getSqrtPriceTarget`); `computeSwapStep`; the remaining and
   calculated amounts; the protocol's part of the fee; the **credit** to the fee growth of the
   input side, `simpleMulDiv(feeAmount, 2^128, liquidity)` with the product unchecked, made only
   when the active liquidity is positive and added with wrapping; the crossing of an initialised
   tick (`crossTick`, its `liquidityNet` negated leftward, `addDelta`), and the stored tick:
   `tickNext − 1` leftward, `tickNext` rightward, `getTickAtSqrtPrice` when the price moved
   without reaching the next tick;
3. the end: the books written back and the swap's delta through `toInt128`.

**The credits** (`StepCredit`) are emitted from the arithmetic, one per step, whatever is stored:
the stored tick the step starts in and the growth it adds (zero when no liquidity is active).
**How the loop ends**: the contract's loop runs until the amount is used up or the price limit is
reached. Here the loop takes fuel, and running out is the outcome `outOfFuel`, distinct from a
revert and from a swap that made no steps (appendix K22). `swapFuel = 2^21` exceeds the number of
ticks (`2 · 887272 + 1`), and each step that does not end the loop moves the stored tick strictly
in the swap's direction: `Blanc/CL/SwapFuel.lean` proves that this fuel suffices
(`swap_ne_outOfFuel`, for a tick spacing in `[1, 32767]`, a stored tick in
`[MIN_TICK − 1, MAX_TICK]`, an `int256` amount and fees of at most 100%), and `swapWith_mono`
below that an outcome `ok` or `revert` is the same for every larger fuel.

The before-callback's effect on the amount is `beforeSwapAmount` (`Hooks.beforeSwap`): it may
leave nothing to swap; a change of the swap's kind (exact input to output or back) reverts.
-/

namespace Blanc.CL

open SqrtPriceMath SwapMath TickMath

/-- A pool as a swap reads it: the stored words, with no field that storage does not hold. -/
structure PoolView where
  /-- `slot0.sqrtPriceX96`. -/
  sqrtPrice : Nat
  /-- `slot0.tick`. -/
  tick : Int
  /-- `slot0.protocolFee`, the packed `uint24` of both directions. -/
  protocolFee : Nat
  /-- `slot0.lpFee`. -/
  lpFee : Nat
  /-- `liquidity`, the active liquidity. -/
  liquidity : Nat
  feeGrowthGlobal0 : Nat
  feeGrowthGlobal1 : Nat
  /-- The pool key's tick spacing. -/
  tickSpacing : Int
  /-- `tickBitmap`, by word position. -/
  bitmap : Int → Nat
  /-- `ticks`, by tick. -/
  ticks : Int → TickInfo

/-- A side's global fee growth. -/
def PoolView.feeGrowthGlobal (v : PoolView) (i : Fin 2) : Nat :=
  if i = 0 then v.feeGrowthGlobal0 else v.feeGrowthGlobal1

/-- The swap's effective parameters as `Pool.swap` receives them (`Pool.SwapParams` less the
tick spacing, which is the pool's): the amount after the before-callback (negative for an exact
input), the direction, the price limit, and the LP-fee override the callback returned. -/
structure SwapParams where
  amountSpecified : Int
  zeroForOne : Bool
  sqrtPriceLimit : Nat
  lpFeeOverride : Nat

/-- One step's credit: the stored tick the step starts in, and the fee growth it adds on the
input side. Growth is a `uint256` scaled by `2^128` per unit of active liquidity. -/
structure StepCredit where
  tick : Int
  growth : Jaune.U256
deriving DecidableEq

/-- The state `Pool.swap` carries through its loop. -/
structure SwapState where
  remaining : Int
  calculated : Int
  sqrtPrice : Nat
  tick : Int
  liquidity : Nat
  /-- `step.feeGrowthGlobalX128`: the input side's global growth, stored at the end. -/
  feeGrowth : Nat
  amountToProtocol : Nat
  ticks : Int → TickInfo
  /-- The step credits so far, latest first. -/
  credits : List StepCredit

/-- What a swap that returns produces. -/
structure SwapResult where
  /-- The pool's stored words after the swap. -/
  view : PoolView
  /-- `swapDelta`: `(amount0, amount1)` from the pool's side. -/
  delta : Int × Int
  amountToProtocol : Nat
  swapFee : Nat
  /-- The step credits, in step order. -/
  credits : List StepCredit

/-- How a computation of the swap ends: it returns, the contract reverts, or the fuel ran out
(which says nothing about the contract). -/
inductive Outcome (α : Type) where
  | ok : α → Outcome α
  | revert : Outcome α
  | outOfFuel : Outcome α

/-- `Outcome` from `Option`: `none` is a revert. -/
def Outcome.ofOption {α : Type} : Option α → Outcome α
  | some a => .ok a
  | none => .revert

def Outcome.map {α β : Type} (f : α → β) : Outcome α → Outcome β
  | .ok a => .ok (f a)
  | .revert => .revert
  | .outOfFuel => .outOfFuel

/-- One iteration of `Pool.swap`'s loop body, from state `s`; `none` is a revert. -/
def swapStep (v : PoolView) (q : SwapParams) (protocolFee swapFee : Nat) (s : SwapState) :
    Option SwapState := do
  let zf := q.zeroForOne
  let start := s.sqrtPrice
  let (tickNext0, initialized) :=
    TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing zf
  let tickNext := if tickNext0 ≤ -887272 then -887272 else if 887272 ≤ tickNext0 then 887272
    else tickNext0
  let pNext ← getSqrtPriceAtTick tickNext
  let r ← computeSwapStep s.sqrtPrice (getSqrtPriceTarget zf pNext q.sqrtPriceLimit)
    s.liquidity s.remaining swapFee
  -- the amounts: exact output (`amountSpecified > 0`) or exact input
  let (remaining, calculated) ←
    if 0 < q.amountSpecified then do
      let amtOut ← toInt256 r.amountOut
      let paid ← checkedAddW r.amountIn r.feeAmount
      let paid ← toInt256 paid
      let calcd ← checkedI 256 (s.calculated - paid)
      pure (wrapI 256 (s.remaining - amtOut), calcd)            -- `-=` unchecked
    else do
      let paid ← toInt256 (addW r.amountIn r.feeAmount)      -- `+` unchecked
      let amtOut ← toInt256 r.amountOut
      let calcd ← checkedI 256 (s.calculated + amtOut)
      pure (wrapI 256 (s.remaining + paid), calcd)            -- `+=` unchecked
  -- the protocol's part, then the positions' credit
  let delta := protocolPart protocolFee swapFee r.amountIn r.feeAmount
  let fee := lpPart protocolFee swapFee r.amountIn r.feeAmount   -- `feeAmount -= delta`
  let growth := if 0 < s.liquidity then growthCredit fee s.liquidity else 0
  let feeGrowth := if 0 < s.liquidity then addW s.feeGrowth growth else s.feeGrowth
  let credit : StepCredit := ⟨s.tick, Jaune.Nat.toU256 growth⟩
  let base : SwapState :=
    { s with remaining := remaining, calculated := calculated, sqrtPrice := r.sqrtPriceNext,
             feeGrowth := feeGrowth,
             amountToProtocol := addW s.amountToProtocol delta,
             credits := credit :: s.credits }
  if r.sqrtPriceNext = pNext then
    -- the next tick's price is reached: cross it if initialised
    let crossed ← if initialized then do
        let g0 := if zf then feeGrowth else v.feeGrowthGlobal0
        let g1 := if zf then v.feeGrowthGlobal1 else feeGrowth
        let info := s.ticks tickNext
        let info' : TickInfo := { info with
          feeGrowthOutside0 := crossOutside g0 info.feeGrowthOutside0,
          feeGrowthOutside1 := crossOutside g1 info.feeGrowthOutside1 }
        let net := if zf then wrapI 128 (-info.liquidityNet) else info.liquidityNet
        let liq ← LiquidityMath.addDelta s.liquidity net
        pure { base with liquidity := liq,
                         ticks := fun t => if t = tickNext then info' else s.ticks t }
      else pure base
    pure { crossed with tick := if zf then wrapI 24 (tickNext - 1) else tickNext }
  else if r.sqrtPriceNext ≠ start then do
    let t ← getTickAtSqrtPrice r.sqrtPriceNext
    pure { base with tick := t }
  else pure base

/-- The loop of `Pool.swap`: `while (!(remaining == 0 || price == limit))`, with fuel. -/
def swapLoop (v : PoolView) (q : SwapParams) (protocolFee swapFee : Nat) :
    Nat → SwapState → Outcome SwapState
  | 0, s => if s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit then .ok s else .outOfFuel
  | n + 1, s =>
    if s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit then .ok s
    else match swapStep v q protocolFee swapFee s with
      | none => .revert
      | some s' => swapLoop v q protocolFee swapFee n s'

/-- The default fuel: more than the number of ticks. -/
def swapFuel : Nat := 2 ^ 21

/-- `Pool.swap(self, params)` on the view `v`, with `fuel` loop iterations. -/
def swapWith (fuel : Nat) (v : PoolView) (q : SwapParams) : Outcome SwapResult :=
  match swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride with
  | none => .revert
  | some (protocolFee, _lpFee, swapFee) =>
    if maxSwapFee ≤ swapFee ∧ 0 < q.amountSpecified then .revert      -- `InvalidFeeForExactOut`
    else if q.amountSpecified = 0 then .ok ⟨v, (0, 0), 0, swapFee, []⟩
    else if q.zeroForOne ∧ (v.sqrtPrice ≤ q.sqrtPriceLimit ∨ q.sqrtPriceLimit ≤ minSqrtPrice) then
      .revert                                    -- `PriceLimitAlreadyExceeded` / `OutOfBounds`
    else if !q.zeroForOne ∧ (q.sqrtPriceLimit ≤ v.sqrtPrice ∨ maxSqrtPrice ≤ q.sqrtPriceLimit)
      then .revert
    else
      let s0 : SwapState :=
        { remaining := q.amountSpecified, calculated := 0, sqrtPrice := v.sqrtPrice,
          tick := v.tick, liquidity := v.liquidity,
          feeGrowth := if q.zeroForOne then v.feeGrowthGlobal0 else v.feeGrowthGlobal1,
          amountToProtocol := 0, ticks := v.ticks, credits := [] }
      match swapLoop v q protocolFee swapFee fuel s0 with
      | .revert => .revert
      | .outOfFuel => .outOfFuel
      | .ok s =>
        let view : PoolView :=
          { v with sqrtPrice := s.sqrtPrice, tick := s.tick, liquidity := s.liquidity,
                   ticks := s.ticks,
                   feeGrowthGlobal0 := if q.zeroForOne then s.feeGrowth else v.feeGrowthGlobal0,
                   feeGrowthGlobal1 := if q.zeroForOne then v.feeGrowthGlobal1 else s.feeGrowth }
        let specified := wrapI 256 (q.amountSpecified - s.remaining)
        let pair : Option (Int × Int) :=
          if q.zeroForOne != decide (q.amountSpecified < 0) then
            match toInt128 s.calculated, toInt128 specified with
            | some a, some b => some (a, b)
            | _, _ => none
          else
            match toInt128 specified, toInt128 s.calculated with
            | some a, some b => some (a, b)
            | _, _ => none
        match pair with
        | none => .revert
        | some d => .ok ⟨view, d, s.amountToProtocol, swapFee, s.credits.reverse⟩

/-! ### The fuel

A run of the loop that returns, or reverts, is a property of the contract's loop and not of the
fuel: more fuel gives the same outcome (`swapLoop_mono`, `swapWith_mono`). Only `outOfFuel` can
change with the fuel. -/

/-- The loop's outcome is stable in the fuel once it is `ok` or `revert`. -/
theorem swapLoop_mono {v : PoolView} {q : SwapParams} {pf sf : Nat} :
    ∀ {n m : Nat} {s : SwapState}, n ≤ m → swapLoop v q pf sf n s ≠ .outOfFuel →
      swapLoop v q pf sf m s = swapLoop v q pf sf n s
  | 0, 0, _, _, _ => rfl
  | 0, m + 1, s, _, h => by
    unfold swapLoop at h ⊢
    by_cases hc : s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit
    · simp only [hc, ite_true]
    · simp only [hc, ite_false] at h
      exact absurd rfl h
  | n + 1, 0, _, hle, _ => absurd hle (Nat.not_succ_le_zero n)
  | n + 1, m + 1, s, hle, h => by
    unfold swapLoop at h ⊢
    by_cases hc : s.remaining = 0 ∨ s.sqrtPrice = q.sqrtPriceLimit
    · simp only [hc, ite_true]
    · simp only [hc, ite_false] at h ⊢
      cases hs : swapStep v q pf sf s with
      | none => rfl
      | some s' =>
        simp only [hs] at h ⊢
        exact swapLoop_mono (Nat.le_of_succ_le_succ hle) h

/-- `Pool.swap`'s outcome is stable in the fuel once it is `ok` or `revert`. -/
theorem swapWith_mono {v : PoolView} {q : SwapParams} {n m : Nat} (hle : n ≤ m)
    (h : swapWith n v q ≠ .outOfFuel) : swapWith m v q = swapWith n v q := by
  unfold swapWith at h ⊢
  split
  · rfl
  · rename_i pf lp sf hf
    simp only [hf] at h
    split
    · rfl
    · rename_i h1
      simp only [h1, ite_false] at h
      split
      · rfl
      · rename_i h2
        simp only [h2, ite_false] at h
        split
        · rfl
        · rename_i h3
          simp only [h3, ite_false] at h
          split
          · rfl
          · rename_i h4
            simp only [h4, ite_false] at h ⊢
            generalize SwapState.mk q.amountSpecified 0 v.sqrtPrice v.tick v.liquidity
              (if q.zeroForOne then v.feeGrowthGlobal0 else v.feeGrowthGlobal1) 0 v.ticks [] = s0
              at h ⊢
            have hl : swapLoop v q pf sf n s0 ≠ .outOfFuel := by
              intro e; rw [e] at h; exact h rfl
            rw [swapLoop_mono hle hl]

/-- `Pool.swap` with the default fuel. -/
def swap (v : PoolView) (q : SwapParams) : Outcome SwapResult := swapWith swapFuel v q

/-- **The step credits of a swap**, as the arithmetic specification computes them from the pool
as the swap finds it (after its before-callback) and the swap's effective parameters. A swap of
amount zero has no steps (`.ok []`); a revert or exhausted fuel is not a list. -/
def swapCredits (v : PoolView) (q : SwapParams) : Outcome (List StepCredit) :=
  (swap v q).map (·.credits)

/-- The credit a donation makes on side `i`: `simpleMulDiv(amount, 2^128, liquidity)` at the
stored tick, when the amount is positive; `Pool.donate` reverts on zero liquidity or an amount
of `2^127` or more. -/
def donateCredit (v : PoolView) (amount0 amount1 : Nat) (i : Fin 2) : Option StepCredit :=
  if v.liquidity = 0 ∨ 2 ^ 127 ≤ amount0 ∨ 2 ^ 127 ≤ amount1 then none
  else
    let amount := if i = 0 then amount0 else amount1
    some ⟨v.tick, Jaune.Nat.toU256 (if 0 < amount then growthCredit amount v.liquidity else 0)⟩

/-- `Hooks.beforeSwap`'s change to the amount: the callback's specified delta is added (checked
`int256`); the swap's kind may not change (`HookDeltaExceedsSwapAmount`), and an amount of zero
is allowed, leaving nothing to swap. -/
def beforeSwapAmount (amountSpecified hookDeltaSpecified : Int) : Option Int :=
  if hookDeltaSpecified = 0 then some amountSpecified
  else
    match checkedI 256 (amountSpecified + hookDeltaSpecified) with
    | none => none
    | some a =>
      if (if amountSpecified < 0 then 0 < a else a < 0) then none else some a

/-- `Hooks.beforeSwap`'s LP-fee override: read from the callback's return only for a
dynamic-fee pool, zero (no override) otherwise. -/
def beforeSwapFeeOverride (keyFee returnedFee : Nat) : Nat :=
  if LPFeeLibrary.isDynamicFee keyFee then returnedFee % 2 ^ 24 else 0

/-! ### The four corner cases of appendix K22, stated -/

/-- Nothing to swap: an amount of zero gives no steps, whatever the pool (when the fees are
valid and the amount is not an exact output at 100%). -/
theorem swapCredits_zero {v : PoolView} {q : SwapParams} (h0 : q.amountSpecified = 0)
    {pf lp sf : Nat} (hf : swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride
      = some (pf, lp, sf)) :
    swapCredits v q = .ok [] := by
  unfold swapCredits swap swapWith
  rw [hf]
  simp only [Outcome.map, h0, lt_self_iff_false, and_false, ↓reduceIte]

/-- The kind of a swap never changes across the before-callback. -/
theorem beforeSwapAmount_kind {a d a' : Int} (h : beforeSwapAmount a d = some a') :
    (a < 0 → a' ≤ 0) ∧ (0 ≤ a → 0 ≤ a') := by
  unfold beforeSwapAmount at h
  split at h
  · simp only [Option.some.injEq] at h; omega
  · split at h
    · simp only [reduceCtorEq] at h
    · split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega

/-- An exact output at a fee of 100% or more reverts. -/
theorem swap_exactOut_fullFee {v : PoolView} {q : SwapParams} (hpos : 0 < q.amountSpecified)
    {pf lp sf : Nat} (hf : swapFees v.protocolFee q.zeroForOne v.lpFee q.lpFeeOverride
      = some (pf, lp, sf)) (hfee : maxSwapFee ≤ sf) :
    swapWith n v q = .revert := by
  unfold swapWith; rw [hf]; simp only [hfee, hpos, and_self, ↓reduceIte]

/-- At a fee of 100% an exact-input step has input zero or reaches its target
(`computeSwapStep_fullFee_exactIn_spec` says more: the input is always zero, and a step that does
not reach its target takes the whole budget as fee and leaves the price where it was). -/
theorem computeSwapStep_fullFee_exactIn {p target L : Nat} {a : Int} (ha : a < 0)
    {r : StepResult} (h : computeSwapStep p target L a maxSwapFee = some r) :
    r.amountIn = 0 ∨ r.sqrtPriceNext = target := by
  unfold computeSwapStep at h
  have hz : subW maxSwapFee maxSwapFee = 0 := by
    rw [subW_of_le (le_refl _) (by unfold maxSwapFee; norm_num only)]; simp only [tsub_self]
  have hm : FullMath.mulDiv (wrapU 256 (-a)) 0 maxSwapFee = some 0 := by
    rw [FullMath.mulDiv_of_cond (by unfold maxSwapFee; norm_num only) (by simp only [mul_zero,
      Nat.zero_div, Nat.reducePow, Nat.ofNat_pos])]; simp only [mul_zero,
      Nat.zero_div]
  simp only [ha, ite_true, hz, hm] at h
  generalize (if decide (target ≤ p) = true then getAmount0Delta target p L true
    else getAmount1Delta p target L true) = T at h
  cases T with
  | none => simp only [reduceCtorEq] at h
  | some ainT =>
    simp only at h
    by_cases hle : ainT ≤ 0
    · simp only [hle, ite_true] at h
      generalize (if decide (target ≤ p) = true then getAmount1Delta target p L false
        else getAmount0Delta p target L false) = O at h
      cases O with
      | none => simp only [Option.map_none, reduceCtorEq] at h
      | some o => simp only [Option.map_some, Option.some.injEq] at h; subst h; right; rfl
    · simp only [hle, ite_false] at h
      generalize getNextSqrtPriceFromInput p L 0 (decide (target ≤ p)) = N at h
      cases N with
      | none => simp only [Option.map_none, reduceCtorEq] at h
      | some nx =>
        simp only [Option.map_some] at h
        generalize (if decide (target ≤ p) = true then getAmount1Delta nx p L false
          else getAmount0Delta p nx L false) = O at h
        cases O with
        | none => simp only [Option.map_none, reduceCtorEq] at h
        | some o => simp only [Option.map_some, Option.some.injEq] at h; subst h; left; rfl

/-- A step's next price from an input of zero is the price itself. -/
theorem getNextSqrtPriceFromInput_zero {p L nx : Nat} {zf : Bool}
    (h : getNextSqrtPriceFromInput p L 0 zf = some nx) : nx = p := by
  unfold getNextSqrtPriceFromInput at h
  split at h
  · cases h
  · rename_i h0
    split at h
    · unfold getNextSqrtPriceFromAmount0RoundingUp at h
      simp only [ite_true, Option.some.injEq] at h
      exact h.symm
    · unfold getNextSqrtPriceFromAmount1RoundingDown at h
      simp only [ite_true, Nat.zero_mul, Nat.zero_le, solDiv, checkedAddW, toUint160,
        Nat.zero_div] at h
      rw [ite_eq_right (by omega)] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i den hden
        split at hden
        · have e := Option.some.inj hden
          split at h
          · rw [← Option.some.inj h, ← e, Nat.add_zero]
          · cases h
        · cases hden

/-- At a fee of 100%, an exact-input step takes no input, and either reaches its target or takes
the whole budget as fee and leaves the price where it was. -/
theorem computeSwapStep_fullFee_exactIn_spec {p target L : Nat} {a : Int} (ha : a < 0)
    {r : StepResult} (h : computeSwapStep p target L a maxSwapFee = some r) :
    r.amountIn = 0 ∧
      (r.sqrtPriceNext = target ∨ (r.sqrtPriceNext = p ∧ r.feeAmount = wrapU 256 (-a))) := by
  unfold computeSwapStep at h
  have hz : subW maxSwapFee maxSwapFee = 0 := by
    rw [subW_of_le (le_refl _) (by unfold maxSwapFee; norm_num only)]; exact Nat.sub_self _
  have hm : FullMath.mulDiv (wrapU 256 (-a)) 0 maxSwapFee = some 0 := by
    rw [FullMath.mulDiv_of_cond (by unfold maxSwapFee; norm_num only)
      (by rw [Nat.mul_zero, Nat.zero_div]; norm_num only), Nat.mul_zero, Nat.zero_div]
  simp only [ha, ite_true, hz, hm] at h
  generalize (if decide (target ≤ p) = true then getAmount0Delta target p L true
    else getAmount1Delta p target L true) = T at h
  cases T with
  | none => cases h
  | some ainT =>
    simp only at h
    by_cases hle : ainT ≤ 0
    · simp only [hle, ite_true] at h
      generalize (if decide (target ≤ p) = true then getAmount1Delta target p L false
        else getAmount0Delta p target L false) = O at h
      cases O with
      | none => cases h
      | some o =>
        simp only [Option.map_some, Option.some.injEq] at h; subst h
        exact ⟨by show ainT = 0; omega, Or.inl rfl⟩
    · simp only [hle, ite_false] at h
      generalize hN : getNextSqrtPriceFromInput p L 0 (decide (target ≤ p)) = N at h
      cases N with
      | none => cases h
      | some nx =>
        simp only [Option.map_some] at h
        generalize (if decide (target ≤ p) = true then getAmount1Delta nx p L false
          else getAmount0Delta p nx L false) = O at h
        cases O with
        | none => cases h
        | some o =>
          simp only [Option.map_some, Option.some.injEq] at h; subst h
          refine ⟨rfl, Or.inr ⟨getNextSqrtPriceFromInput_zero hN, ?_⟩⟩
          show subW (wrapU 256 (-a)) 0 = wrapU 256 (-a)
          rw [subW_of_le (Nat.zero_le _) (wrapU_lt 256 _), Nat.sub_zero]

end Blanc.CL
