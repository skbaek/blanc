import Blanc.CL.Model.State

/-!
# The model's operations on a v4 pool

Each operation follows `Pool.sol` (v4-core `v4.0.0`) in the order of its writes, on the model's
state, with the ghost counters carried unwrapped; every rounding and revert is the contract's,
through `Blanc.CL`'s functions:

* `initPool` (`PoolManager.initialize` and `Pool.initialize`);
* `setProtocolFee`, `setLPFee` (`ProtocolFees.setProtocolFee`, `updateDynamicLPFee`): `slot0`
  only;
* `modifyLiquidity` (`Pool.modifyLiquidity`: `updateTick` twice, the per-tick cap, `flipTick`'s
  alignment check, `getFeeGrowthInside` **after** the ticks are initialised and before any is
  cleared, `Position.update`, `toInt128` of the fees, `clearTick`, the principal amounts at the
  stored tick and price, the active liquidity), returning what the caller is charged
  (`principalDelta + feesAccrued`, `BalanceDelta` addition with its `toInt128`);
* `donate` (`Pool.donate`);
* `swap` (`Pool.swap`), by steps: each step is `SwapMath.computeSwapStep`, its protocol part, its
  credit to the input side's growth (only when liquidity is active), and a crossing
  (`crossTick`, `liquidityNet` negated leftward); each step is recorded (`StepRecord`) for the
  step-by-step law. The bitmap a swap reads is the one the tick records imply
  (`Pool.bitmapWord`); a swap changes no gross liquidity.

A revert is `none`. A position key is the caller's (`PositionKey`): in the manager, the owner is
`msg.sender`. Hooks are outside the pool: an operation's result here is the pool's total delta;
how a hook splits it with the caller moves nothing in the pool.
-/

namespace Blanc.CL.Model

open TickMath SqrtPriceMath SwapMath PositionKey

variable {K : Type} [PositionKey K] [DecidableEq K]

/-! ### Initialise, fees -/

/-- `Pool.tickSpacingToMaxLiquidityPerTick(spacing)` for a positive spacing:
`(2^128 − 1) / numTicks`, `numTicks` the usable ticks of that spacing. -/
def maxLiquidityPerTick (spacing : Int) : Nat :=
  let minT := Int.tdiv (-887272) spacing - (if Int.tmod (-887272) spacing < 0 then 1 else 0)
  let maxT := Int.tdiv 887272 spacing
  (2 ^ 128 - 1) / (maxT - minT + 1).toNat

/-- The cleared pool at a price: what `PoolManager.initialize` leaves, from the key's fee and
spacing. Reverts on a spacing out of `[1, 32767]`, an invalid static fee, or a price outside
`[MIN_SQRT_PRICE, MAX_SQRT_PRICE)`. A dynamic-fee pool starts with LP fee `0`. -/
def initPool (keyFee : Nat) (spacing : Int) (sqrtP : Nat) : Option (Pool K) :=
  if spacing < 1 ∨ 32767 < spacing then none
  else
    let lp : Option Nat :=
      if LPFeeLibrary.isDynamicFee keyFee then some 0
      else if keyFee ≤ LPFeeLibrary.maxLPFee then some keyFee else none
    match lp, getTickAtSqrtPrice sqrtP with
    | some l, some t =>
      some { sqrtPrice := sqrtP, tick := t, protocolFee := 0, lpFee := l, tickSpacing := spacing,
             liquidity := 0, global0 := 0, global1 := 0, ticks := fun _ => default, live := ∅,
             pos := fun _ => default }
    | _, _ => none

/-- `Pool.setProtocolFee`: the packed protocol fee (validated by the manager: each direction at
most `1000` pips). -/
def setProtocolFee (s : Pool K) (packed : Nat) : Option (Pool K) :=
  if packed < 2 ^ 24 ∧ packed % 4096 ≤ 1000 ∧ packed / 4096 ≤ 1000 then
    some { s with protocolFee := packed }
  else none

/-- `Pool.setLPFee` (`updateDynamicLPFee`, validated). -/
def setLPFee (s : Pool K) (fee : Nat) : Option (Pool K) :=
  if fee ≤ LPFeeLibrary.maxLPFee then some { s with lpFee := fee } else none

/-! ### Liquidity -/

/-- `Pool.updateTick(tick, liquidityDelta, upper)`: the gross liquidity through `addDelta`, the
outside growths initialised to the global growths when the tick was empty and is at or below
the stored tick, the net liquidity checked as `int128`. Returns the pool, whether the tick
flipped, and the gross liquidity after. -/
def updateTick (s : Pool K) (t d : Int) (upper : Bool) : Option (Pool K × Bool × Nat) :=
  let info := s.ticks t
  match LiquidityMath.addDelta info.gross d,
      checkedI 128 (if upper then info.net - d else info.net + d) with
  | some grossAfter, some net =>
    let flipped := decide (grossAfter = 0) != decide (info.gross = 0)
    let init := info.gross = 0 ∧ t ≤ s.tick
    let o0 := if init then s.global0 else info.out0
    let o1 := if init then s.global1 else info.out1
    some ({ s with ticks := Function.update s.ticks t ⟨grossAfter, net, o0, o1⟩ }, flipped,
      grossAfter)
  | _, _ => none

/-- `Pool.clearTick`. -/
def clearTick (s : Pool K) (t : Int) : Pool K :=
  { s with ticks := Function.update s.ticks t default }

/-- The ticks part of `Pool.modifyLiquidity` for `d ≠ 0`: both `updateTick`s, the per-tick cap
on an addition (`TickLiquidityOverflow`), and `flipTick`'s alignment check
(`TickMisaligned`). -/
def updateTicks (s : Pool K) (lo hi d : Int) : Option (Pool K × Bool × Bool) :=
  match updateTick s lo d false with
  | none => none
  | some (a, flL, gL) =>
    match updateTick a hi d true with
    | none => none
    | some (b, flU, gU) =>
      let cap := maxLiquidityPerTick s.tickSpacing
      if 0 ≤ d ∧ (cap < gL ∨ cap < gU) then none
      else if (flL ∧ lo % s.tickSpacing ≠ 0) ∨ (flU ∧ hi % s.tickSpacing ≠ 0) then none
      else some (b, flL, flU)

/-- `BalanceDelta` addition: each side's sum through `toInt128`. -/
def addDelta128 (a b : Int × Int) : Option (Int × Int) :=
  match toInt128 (a.1 + b.1), toInt128 (a.2 + b.2) with
  | some x, some y => some (x, y)
  | _, _ => none

/-- **`modifyLiquidity`** of position `k` by `d` (the manager's `liquidityDelta.toInt128()`
first). Returns the pool and the charge: the negation of the caller's
`principalDelta + feesAccrued`. -/
def modifyLiquidity (s : Pool K) (k : K) (d : Int) : Option (Pool K × Charge) :=
  let lo := lower k
  let hi := upper k
  if ¬ InI 128 d ∨ ¬ checkTicks lo hi then none
  else
    let ticked : Option (Pool K × Bool × Bool) :=
      if d ≠ 0 then updateTicks s lo hi d else some (s, false, false)
    match ticked with
    | none => none
    | some (s1, flL, flU) =>
      let in0 := s1.insideU 0 lo hi
      let in1 := s1.insideU 1 lo hi
      let p := s1.pos k
      match positionUpdate p.liquidity d (wrapU 256 in0) (wrapU 256 in1)
          (wrapU 256 p.last0) (wrapU 256 p.last1) with
      | none => none
      | some (L', fees0, fees1) =>
        match feeDelta fees0 fees1 with
        | none => none
        | some feesAccrued =>
          let s2 : Pool K :=
            { s1 with pos := Function.update s1.pos k ⟨L', in0, in1⟩,
                      live := if 0 < L' then insert k s1.live else s1.live.erase k }
          let s3 := if d < 0 then
              (if flU then fun x => clearTick x hi else id)
                ((if flL then fun x => clearTick x lo else id) s2)
            else s2
          let principal : Option ((Int × Int) × Nat) :=
            if d = 0 then some ((0, 0), s3.liquidity)
            else
              match modifyLiquidityDelta s3.tick lo hi s3.sqrtPrice d,
                  modifyLiquidityActive s3.tick lo hi s3.liquidity d with
              | some δ, some act => some (δ, act)
              | _, _ => none
          match principal with
          | none => none
          | some (δ, act) =>
            match addDelta128 δ feesAccrued with
            | none => none
            | some (c0, c1) => some ({ s3 with liquidity := act }, ⟨-c0, -c1, 0, 0⟩)

/-! ### Donate -/

/-- **`donate`**: reverts on no active liquidity or an amount of `2^127` or more; credits each
positive amount's `growthCredit` to the global growth (unwrapped here, wrapping in storage);
charges the two amounts. -/
def donate (s : Pool K) (a0 a1 : Nat) : Option (Pool K × Charge) :=
  if s.liquidity = 0 ∨ 2 ^ 127 ≤ a0 ∨ 2 ^ 127 ≤ a1 then none
  else
    some ({ s with
      global0 := if 0 < a0 then s.global0 + growthCredit a0 s.liquidity else s.global0,
      global1 := if 0 < a1 then s.global1 + growthCredit a1 s.liquidity else s.global1 },
      ⟨a0, a1, 0, 0⟩)

/-! ### Swap -/

/-- What one swap step did, for the step-by-step law: the stored tick it started in, its price
interval, the active liquidity over it, the step's amounts, the protocol's part, the growth it
credited, and the tick it crossed. -/
structure StepRecord where
  tick : Int
  priceStart : Nat
  priceEnd : Nat
  liquidity : Nat
  amountIn : Nat
  amountOut : Nat
  feeAmount : Nat
  protocol : Nat
  credit : Nat
  crossed : Option Int
deriving DecidableEq, Repr

/-- The swap loop's state on the model: as `Blanc.CL.SwapState`, with the input side's running
growth unwrapped and the tick records the model's. -/
structure SwapRun where
  remaining : Int
  calculated : Int
  sqrtPrice : Nat
  tick : Int
  liquidity : Nat
  feeGrowth : Int
  amountToProtocol : Nat
  ticks : Int → Tick
  steps : List StepRecord

/-- One iteration of the loop of `Pool.swap` on the model (`Blanc.CL.swapStep` with ghosts). -/
def swapStep (s : Pool K) (q : SwapParams) (protocolFee swapFee : Nat) (r : SwapRun) :
    Option SwapRun := do
  let zf := q.zeroForOne
  let start := r.sqrtPrice
  let (tickNext0, initialized) :=
    TickBitmap.nextInitializedTickWithinOneWord s.bitmapWord r.tick s.tickSpacing zf
  let tickNext := if tickNext0 ≤ -887272 then -887272 else if 887272 ≤ tickNext0 then 887272
    else tickNext0
  let pNext ← getSqrtPriceAtTick tickNext
  let st ← computeSwapStep r.sqrtPrice (getSqrtPriceTarget zf pNext q.sqrtPriceLimit)
    r.liquidity r.remaining swapFee
  let (remaining, calculated) ←
    if 0 < q.amountSpecified then do
      let amtOut ← toInt256 st.amountOut
      let paid ← checkedAddW st.amountIn st.feeAmount
      let paid ← toInt256 paid
      let calcd ← checkedI 256 (r.calculated - paid)
      pure (wrapI 256 (r.remaining - amtOut), calcd)
    else do
      let paid ← toInt256 (addW st.amountIn st.feeAmount)
      let amtOut ← toInt256 st.amountOut
      let calcd ← checkedI 256 (r.calculated + amtOut)
      pure (wrapI 256 (r.remaining + paid), calcd)
  let delta := protocolPart protocolFee swapFee st.amountIn st.feeAmount
  let fee := subW st.feeAmount delta
  let growth := if 0 < r.liquidity then growthCredit fee r.liquidity else 0
  let feeGrowth := r.feeGrowth + growth
  let record (crossed : Option Int) : StepRecord :=
    ⟨r.tick, start, st.sqrtPriceNext, r.liquidity, st.amountIn, st.amountOut, st.feeAmount,
      delta, growth, crossed⟩
  let base : SwapRun :=
    { r with remaining := remaining, calculated := calculated, sqrtPrice := st.sqrtPriceNext,
             feeGrowth := feeGrowth, amountToProtocol := addW r.amountToProtocol delta }
  if st.sqrtPriceNext = pNext then
    let crossed ← if initialized then do
        let g0 := if zf then feeGrowth else s.global0
        let g1 := if zf then s.global1 else feeGrowth
        let info := r.ticks tickNext
        let info' : Tick := { info with out0 := g0 - info.out0, out1 := g1 - info.out1 }
        let net := if zf then wrapI 128 (-info.net) else info.net
        let liq ← LiquidityMath.addDelta r.liquidity net
        pure ({ base with liquidity := liq, ticks := Function.update r.ticks tickNext info' },
          some tickNext)
      else pure (base, none)
    pure { crossed.1 with tick := if zf then wrapI 24 (tickNext - 1) else tickNext,
                          steps := record crossed.2 :: r.steps }
  else if st.sqrtPriceNext ≠ start then do
    let t ← getTickAtSqrtPrice st.sqrtPriceNext
    pure { base with tick := t, steps := record none :: r.steps }
  else pure { base with steps := record none :: r.steps }

/-- The loop, with fuel; running out is `outOfFuel`. -/
def swapLoop (s : Pool K) (q : SwapParams) (protocolFee swapFee : Nat) :
    Nat → SwapRun → Outcome SwapRun
  | 0, r => if r.remaining = 0 ∨ r.sqrtPrice = q.sqrtPriceLimit then .ok r else .outOfFuel
  | n + 1, r =>
    if r.remaining = 0 ∨ r.sqrtPrice = q.sqrtPriceLimit then .ok r
    else match swapStep s q protocolFee swapFee r with
      | none => .revert
      | some r' => swapLoop s q protocolFee swapFee n r'

/-- What a model swap returns: the pool, the charge, the swap's delta (the caller's side), the
fee in force, and the steps in order. -/
structure SwapOut (K : Type) where
  pool : Pool K
  charge : Charge
  delta : Int × Int
  swapFee : Nat
  steps : List StepRecord

/-- **`swap`** on the model with the swap's effective parameters (after the before-callback),
with `fuel` loop iterations. The charge is the negated delta, and the protocol's part on the
input side. -/
def swapWith (fuel : Nat) (s : Pool K) (q : SwapParams) : Outcome (SwapOut K) :=
  match swapFees s.protocolFee q.zeroForOne s.lpFee q.lpFeeOverride with
  | none => .revert
  | some (protocolFee, _lpFee, swapFee) =>
    if maxSwapFee ≤ swapFee ∧ 0 < q.amountSpecified then .revert
    else if q.amountSpecified = 0 then .ok ⟨s, ⟨0, 0, 0, 0⟩, (0, 0), swapFee, []⟩
    else if q.zeroForOne ∧ (s.sqrtPrice ≤ q.sqrtPriceLimit ∨ q.sqrtPriceLimit ≤ minSqrtPrice) then
      .revert
    else if !q.zeroForOne ∧ (q.sqrtPriceLimit ≤ s.sqrtPrice ∨ maxSqrtPrice ≤ q.sqrtPriceLimit)
      then .revert
    else
      let r0 : SwapRun :=
        { remaining := q.amountSpecified, calculated := 0, sqrtPrice := s.sqrtPrice,
          tick := s.tick, liquidity := s.liquidity,
          feeGrowth := if q.zeroForOne then s.global0 else s.global1,
          amountToProtocol := 0, ticks := s.ticks, steps := [] }
      match swapLoop s q protocolFee swapFee fuel r0 with
      | .revert => .revert
      | .outOfFuel => .outOfFuel
      | .ok r =>
        let pool : Pool K :=
          { s with sqrtPrice := r.sqrtPrice, tick := r.tick, liquidity := r.liquidity,
                   ticks := r.ticks,
                   global0 := if q.zeroForOne then r.feeGrowth else s.global0,
                   global1 := if q.zeroForOne then s.global1 else r.feeGrowth }
        let specified := wrapI 256 (q.amountSpecified - r.remaining)
        let pair : Option (Int × Int) :=
          if q.zeroForOne != decide (q.amountSpecified < 0) then
            match toInt128 r.calculated, toInt128 specified with
            | some a, some b => some (a, b)
            | _, _ => none
          else
            match toInt128 specified, toInt128 r.calculated with
            | some a, some b => some (a, b)
            | _, _ => none
        match pair with
        | none => .revert
        | some d =>
          let p0 := if q.zeroForOne then r.amountToProtocol else 0
          let p1 := if q.zeroForOne then 0 else r.amountToProtocol
          .ok ⟨pool, ⟨-d.1, -d.2, p0, p1⟩, d, swapFee, r.steps.reverse⟩

/-- `swap` with `Blanc.CL.swapFuel`. -/
def swap (s : Pool K) (q : SwapParams) : Outcome (SwapOut K) := swapWith swapFuel s q

end Blanc.CL.Model
