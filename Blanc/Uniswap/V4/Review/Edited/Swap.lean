import Blanc.CL.Swap

/-!
# EDITED COPY of part of `Blanc/CL/Swap.lean`: a step credit's growth is a 256-bit word

For the Uniswap v4 restatement (user, 2026-12-03 and 2026-12-04). This file copies, from
`Blanc/CL/Swap.lean` at Blanc `9e21dc644`, the definitions that hold or build a step credit:
`StepCredit`, `SwapState`, `SwapResult`, `swapStep`, `swapLoop`, `swapWith`, `swap`, `swapCredits`
and `donateCredit`. Everything else (`PoolView`, `SwapParams`, `Outcome`, `swapFuel`, the fee and
step arithmetic) is the original, unchanged and not copied.

**The one edit**: `StepCredit.growth` is a `U256`, not a `Nat`. Three lines differ from the
original: the field's type, and the two places a credit is built (`swapStep`, `donateCredit`),
which convert the computed growth. The conversion loses nothing: the growth is the result of a
256-bit division of a 256-bit product (`growthCredit_lt`). `StepCredit.tick` is left an `Int`.

**To adopt**: replace the originals in `Blanc/CL/Swap.lean` by these (dropping the namespace
`Next`) and repair their users, which then read a credit's growth through `.toNat` where they add
it to an unwrapped total. Nothing here is proved equal to the original; compare the two files.
-/

namespace Blanc.CL.Next

open Blanc.CL SqrtPriceMath SwapMath TickMath

/-- One step's credit: the stored tick the step starts in, and the growth it adds to the fee
growth of the side paid in, a `uint256` as the contract computes it. The growth is what one unit
of active liquidity earns from the step's fee, scaled by `2^128`; it is not a token amount. -/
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

/-- **The growth of a credit fits in a word**, so the conversion in `swapStep` and `donateCredit`
loses nothing: `growthCredit` is a division of a product reduced modulo `2^256`. -/
theorem growthCredit_lt (amount L : Nat) : growthCredit amount L < 2 ^ 256 := by
  unfold growthCredit UnsafeMath.simpleMulDiv evmDiv mulW
  split
  · exact Nat.two_pow_pos 256
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (Nat.two_pow_pos 256))

end Blanc.CL.Next
