import Blanc.Lift.UniswapV4.PoolManager.SwapIterRules

/-!
# Slice 3 (`swap`), the iteration: the loop state read from the frame, memory and storage

`LoopRel` relates the swap loop's 12-word frame at the header `c190`, the three structs in memory
and the pool's storage to `Blanc/CL`'s loop state `SwapState` and the view `PoolView`.
`ViewSane` is the view-sanity premise (stored tick, spacing, fee); `SlotsApart` the hash-apartness
premise of the pool's storage words, both named so that a history can supply them.

`swapStep_split` cuts `Blanc/CL`'s `swapStep` into the pieces the bytecode computes in turn.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation
open Blanc.CL Blanc.CL.SwapMath Blanc.CL.TickMath Blanc.CL.SqrtPriceMath

/-- The word stored at key `k` of account `a`. -/
def sget (W : Jaune.World) (a : Address) (k : U256) : U256 :=
  (Jaune.State.get W.state a).storage.get k

/-- The tick record of tick `t` in the pool at `pSlot`, read as `Blanc/CL`'s `TickInfo`. -/
structure TickRel (W : Jaune.World) (a : Address) (pSlot : U256) (t : Int) (info : TickInfo) :
    Prop where
  gross : (sget W a (tickWord pSlot (wordOfInt t) 0)).toNat % 2 ^ 128 = info.liquidityGross
  net : ((sget W a (tickWord pSlot (wordOfInt t) 0)).arithmeticShiftRight
    (Bytes.toU256 [128]).toNat).toInt = info.liquidityNet
  out0 : (sget W a (tickWord pSlot (wordOfInt t) 1)).toNat = info.feeGrowthOutside0
  out1 : (sget W a (tickWord pSlot (wordOfInt t) 2)).toNat = info.feeGrowthOutside1

/-- The pool's storage at `pSlot` read as the view `v`, with the tick records `ticks`. -/
structure StorageRel (W : Jaune.World) (a : Address) (pSlot : U256) (v : PoolView)
    (ticks : Int → TickInfo) : Prop where
  bitmap : bitmapAt W a pSlot = v.bitmap
  fg0 : (sget W a (pSlot + Bytes.toU256 [1])).toNat = v.feeGrowthGlobal0
  fg1 : (sget W a (pSlot + Bytes.toU256 [2])).toNat = v.feeGrowthGlobal1
  ticks : ∀ t : Int, -2 ^ 23 ≤ t → t < 2 ^ 23 → TickRel W a pSlot t (ticks t)

/-- **Hash apartness of the pool's words** (a premise, not a theorem about `keccak`): the
fee-growth words 1 and 2 of a tick record are none of the pool's bitmap words, global fee-growth
words, or other tick words. -/
structure SlotsApart (pSlot : U256) : Prop where
  bitmap : ∀ (t : Int) (j : Fin 3) (wp : U256), j ≠ 0 →
    tickWord pSlot (wordOfInt t) j ≠ tickBitmapSlot pSlot wp
  fg1 : ∀ (t : Int) (j : Fin 3), j ≠ 0 → tickWord pSlot (wordOfInt t) j ≠ pSlot + Bytes.toU256 [1]
  fg2 : ∀ (t : Int) (j : Fin 3), j ≠ 0 → tickWord pSlot (wordOfInt t) j ≠ pSlot + Bytes.toU256 [2]
  ticks : ∀ (t t' : Int) (j j' : Fin 3), -2 ^ 23 ≤ t → t < 2 ^ 23 → -2 ^ 23 ≤ t' → t' < 2 ^ 23 →
    j ≠ 0 → (t ≠ t' ∨ j ≠ j') → tickWord pSlot (wordOfInt t) j ≠ tickWord pSlot (wordOfInt t') j'

/-- **View sanity** (a premise the history supplies): the stored tick in `[MIN_TICK − 1,
MAX_TICK]`, a tick spacing in `[1, 32767]`, and a fee of at most 100%. -/
structure ViewSane (v : PoolView) (sf : Nat) (s : SwapState) : Prop where
  tickLo : -887273 ≤ s.tick
  tickHi : s.tick ≤ 887272
  spacingLo : 1 ≤ v.tickSpacing
  spacingHi : v.tickSpacing ≤ 32767
  fee : sf ≤ 1000000

/-- **The loop state at the header `c190`.** The frame `[s0, s1, …, s11]` (`s1` the return address
and `s4` a word the loop does not touch), the memory `M` and the world `W` (account `a`) hold the
`Blanc/CL` state `s` of a swap with parameters `q`, protocol fee `pf` and total fee `sf` over the
view `v` of the pool at slot `s10`. -/
structure LoopRel (a : Address) (W : Jaune.World) (M : Memory)
    (s0 s2 s3 s5 s6 s7 s8 s9 s10 s11 : U256) (v : PoolView) (q : SwapParams) (pf sf : Nat)
    (s : SwapState) : Prop where
  layout : IterLayout s2 s9 s11
  remaining : s0.toInt = s.remaining
  calculated : s3.toInt = s.calculated
  swapFee : (s5.and (Bytes.toU256 [255, 255, 255])).toNat = sf
  protocolFee : (s6.and (Bytes.toU256 [255, 255])).toNat = pf
  atp : s7.toNat = s.amountToProtocol
  zf : s8 = 0 ↔ q.zeroForOne = true
  price : (M.wordAt s11.toNat).toNat = s.sqrtPrice
  priceLt : s.sqrtPrice < 2 ^ 160
  tick : wrapI 24 (M.wordAt (s11.toNat + 32)).toNat = s.tick
  liq : (M.wordAt (s11.toNat + 64)).toNat = s.liquidity
  liqLt : s.liquidity < 2 ^ 128
  fg : (M.wordAt (s9.toNat + 224)).toNat = s.feeGrowth
  amt : (M.wordAt s2.toNat).toInt = q.amountSpecified
  spacing : wrapI 24 (M.wordAt (s2.toNat + 32)).toNat = v.tickSpacing
  limit : (M.wordAt (s2.toNat + 96)).toNat % 2 ^ 160 = q.sqrtPriceLimit
  storage : StorageRel W a s10 v s.ticks

/-! ### `swapStep` in pieces -/

/-- The next initialised tick of the step, clamped to `[MIN_TICK, MAX_TICK]`. -/
def stepTickNext (v : PoolView) (q : SwapParams) (s : SwapState) : Int :=
  let t0 := (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing
    q.zeroForOne).1
  if t0 ≤ -887272 then -887272 else if 887272 ≤ t0 then 887272 else t0

/-- Whether the step's next tick is initialised. -/
def stepInit (v : PoolView) (q : SwapParams) (s : SwapState) : Bool :=
  (TickBitmap.nextInitializedTickWithinOneWord v.bitmap s.tick v.tickSpacing q.zeroForOne).2

/-- The step's remaining and calculated amounts. -/
def stepAmounts (q : SwapParams) (r : StepResult) (s : SwapState) : Option (Int × Int) :=
  if 0 < q.amountSpecified then do
    let amtOut ← toInt256 r.amountOut
    let paid ← checkedAddW r.amountIn r.feeAmount
    let paid ← toInt256 paid
    let calcd ← checkedI 256 (s.calculated - paid)
    pure (wrapI 256 (s.remaining - amtOut), calcd)
  else do
    let paid ← toInt256 (addW r.amountIn r.feeAmount)
    let amtOut ← toInt256 r.amountOut
    let calcd ← checkedI 256 (s.calculated + amtOut)
    pure (wrapI 256 (s.remaining + paid), calcd)

/-- The state after the step's amounts, the protocol's part and the positions' credit. -/
def stepBase (pf sf : Nat) (s : SwapState) (r : StepResult) (rc : Int × Int) : SwapState :=
  let delta := protocolPart pf sf r.amountIn r.feeAmount
  let fee := lpPart pf sf r.amountIn r.feeAmount
  let growth := if 0 < s.liquidity then growthCredit fee s.liquidity else 0
  let feeGrowth := if 0 < s.liquidity then addW s.feeGrowth growth else s.feeGrowth
  { s with remaining := rc.1, calculated := rc.2, sqrtPrice := r.sqrtPriceNext,
           feeGrowth := feeGrowth,
           amountToProtocol := addW s.amountToProtocol delta,
           credits := ⟨s.tick, growth⟩ :: s.credits }

/-- The end of the step: the crossing of an initialised tick and the stored tick. -/
def stepTail (v : PoolView) (zf : Bool) (tickNext : Int) (initialized : Bool) (pNext start : Nat)
    (base : SwapState) : Option SwapState :=
  if base.sqrtPrice = pNext then do
    let crossed ← if initialized then do
        let g0 := if zf then base.feeGrowth else v.feeGrowthGlobal0
        let g1 := if zf then v.feeGrowthGlobal1 else base.feeGrowth
        let info := base.ticks tickNext
        let info' : TickInfo := { info with
          feeGrowthOutside0 := crossOutside g0 info.feeGrowthOutside0,
          feeGrowthOutside1 := crossOutside g1 info.feeGrowthOutside1 }
        let net := if zf then wrapI 128 (-info.liquidityNet) else info.liquidityNet
        let liq ← LiquidityMath.addDelta base.liquidity net
        pure { base with liquidity := liq,
                         ticks := fun t => if t = tickNext then info' else base.ticks t }
      else pure base
    pure { crossed with tick := if zf then wrapI 24 (tickNext - 1) else tickNext }
  else if base.sqrtPrice ≠ start then do
    let t ← getTickAtSqrtPrice base.sqrtPrice
    pure { base with tick := t }
  else pure base

/-- `swapStep` is its pieces in turn. -/
theorem swapStep_split (v : PoolView) (q : SwapParams) (pf sf : Nat) (s : SwapState) :
    swapStep v q pf sf s =
      (getSqrtPriceAtTick (stepTickNext v q s)).bind fun pNext =>
      (computeSwapStep s.sqrtPrice (getSqrtPriceTarget q.zeroForOne pNext q.sqrtPriceLimit)
          s.liquidity s.remaining sf).bind fun r =>
      (stepAmounts q r s).bind fun rc =>
      stepTail v q.zeroForOne (stepTickNext v q s) (stepInit v q s) pNext s.sqrtPrice
        (stepBase pf sf s r rc) := by
  unfold swapStep
  show (getSqrtPriceAtTick (stepTickNext v q s)).bind _ = (getSqrtPriceAtTick (stepTickNext v q s)).bind _
  congr 1
  funext pNext
  show (computeSwapStep _ _ _ _ _).bind _ = (computeSwapStep _ _ _ _ _).bind _
  congr 1
  funext r
  unfold stepAmounts
  by_cases hc : 0 < q.amountSpecified
  · rw [if_pos hc, if_pos hc]
    rcases toInt256 r.amountOut with _ | a1
    · rfl
    rcases checkedAddW r.amountIn r.feeAmount with _ | a2
    · rfl
    dsimp only [bind, Option.bind]
    rcases toInt256 a2 with _ | a3
    · rfl
    dsimp only
    rcases checkedI 256 (s.calculated - a3) with _ | a4
    · rfl
    rfl
  · rw [if_neg hc, if_neg hc]
    rcases toInt256 (addW r.amountIn r.feeAmount) with _ | a1
    · rfl
    dsimp only [bind, Option.bind]
    rcases toInt256 r.amountOut with _ | a2
    · rfl
    dsimp only
    rcases checkedI 256 (s.calculated + a2) with _ | a4
    · rfl
    rfl

end Blanc.Lift.UniswapV4.PoolManager
