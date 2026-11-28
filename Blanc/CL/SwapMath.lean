import Blanc.CL.SqrtPriceMath

/-!
# `SwapMath` and the fee libraries (v4-core `v4.0.0`): integer specification

`SwapMath.getSqrtPriceTarget` and `SwapMath.computeSwapStep`, with `ProtocolFeeLibrary` and
`LPFeeLibrary`, at the contract's widths. `computeSwapStep` runs in an `unchecked` block: its
`MAX_SWAP_FEE - feePips` and `uint256(-amountRemaining)` wrap (`subW`, `wrapU 256`), and its
reverts are those of the `SqrtPriceMath` and `FullMath` calls it makes.

**v4's step keeps the net budget as the input** (appendix E8): when an exact-input step does not
reach its target, its input is the whole remaining budget less the fee, `amountRemainingLessFee`,
and its fee is the rest; it does not recompute the input from the price reached (v3 does).
-/

namespace Blanc.CL

open SqrtPriceMath

namespace SwapMath

/-- `SwapMath.MAX_SWAP_FEE`, 100% in hundredths of a bip. -/
def maxSwapFee : Nat := 1000000

/-- `SwapMath.getSqrtPriceTarget`: `max(next, limit)` for `zeroForOne`, `min(next, limit)`
otherwise (the assembly's `xor`-select). -/
def getSqrtPriceTarget (zeroForOne : Bool) (next limit : Nat) : Nat :=
  if (decide (next < limit) != zeroForOne) then next else limit

/-- What one step computes. -/
structure StepResult where
  sqrtPriceNext : Nat
  amountIn : Nat
  amountOut : Nat
  feeAmount : Nat
deriving DecidableEq, Repr

/-- `SwapMath.computeSwapStep(sqrtPriceCurrentX96, sqrtPriceTargetX96, liquidity,
amountRemaining, feePips)`. A negative `amountRemaining` is an exact input, a nonnegative one an
exact output. -/
def computeSwapStep (p target L : Nat) (amountRemaining : Int) (feePips : Nat) :
    Option StepResult :=
  let zeroForOne := decide (target ≤ p)
  if amountRemaining < 0 then
    let absRem := wrapU 256 (-amountRemaining)               -- `uint256(-amountRemaining)`
    match FullMath.mulDiv absRem (subW maxSwapFee feePips) maxSwapFee with
    | none => none
    | some lessFee =>
      let toTarget :=
        if zeroForOne then getAmount0Delta target p L true else getAmount1Delta p target L true
      match toTarget with
      | none => none
      | some ainT =>
        let reached : Option (Nat × Nat × Nat) :=
          if ainT ≤ lessFee then
            -- `amountIn` capped by the target price
            if feePips = maxSwapFee then some (target, ainT, ainT)
            else (FullMath.mulDivRoundingUp ainT feePips (subW maxSwapFee feePips)).map
              fun fee => (target, ainT, fee)
          else
            -- exhaust the remaining amount; the rest of the budget is the fee
            (getNextSqrtPriceFromInput p L lessFee zeroForOne).map
              fun next => (next, lessFee, subW absRem lessFee)
        match reached with
        | none => none
        | some (next, amountIn, fee) =>
          let out :=
            if zeroForOne then getAmount1Delta next p L false else getAmount0Delta p next L false
          out.map fun amountOut => ⟨next, amountIn, amountOut, fee⟩
  else
    let rem := amountRemaining.toNat                          -- `uint256(amountRemaining)`
    let toTarget :=
      if zeroForOne then getAmount1Delta target p L false else getAmount0Delta p target L false
    match toTarget with
    | none => none
    | some outT =>
      let reached : Option (Nat × Nat) :=
        if rem ≥ outT then some (target, outT)
        else (getNextSqrtPriceFromOutput p L rem zeroForOne).map fun next => (next, rem)
      match reached with
      | none => none
      | some (next, amountOut) =>
        let inp := if zeroForOne then getAmount0Delta next p L true else getAmount1Delta p next L true
        match inp with
        | none => none
        | some amountIn =>
          (FullMath.mulDivRoundingUp amountIn feePips (subW maxSwapFee feePips)).map
            fun fee => ⟨next, amountIn, amountOut, fee⟩

theorem target_left (x l : Nat) : getSqrtPriceTarget true x l = if x < l then l else x := by
  unfold getSqrtPriceTarget
  by_cases hc : x < l
  · rw [if_pos hc, if_neg]
    simp only [decide_eq_true hc, bne_self_eq_false, Bool.false_eq_true, not_false_eq_true]
  · rw [if_neg hc, if_pos]
    simp only [decide_eq_false hc, Bool.bne_true, Bool.not_false]

theorem target_right (x l : Nat) : getSqrtPriceTarget false x l = if x < l then x else l := by
  unfold getSqrtPriceTarget
  by_cases hc : x < l
  · rw [if_pos hc, if_pos]
    simp only [decide_eq_true hc, Bool.bne_false]
  · rw [if_neg hc, if_neg]
    simp only [decide_eq_false hc, Bool.bne_false, Bool.false_eq_true, not_false_eq_true]

end SwapMath

namespace ProtocolFeeLibrary

/-- `ProtocolFeeLibrary.PIPS_DENOMINATOR`. -/
def pipsDenominator : Nat := 1000000

/-- `getZeroForOneFee`: the low 12 bits of the packed `uint24` protocol fee. -/
def getZeroForOneFee (packed : Nat) : Nat := packed % 4096

/-- `getOneForZeroFee`: the packed fee shifted right by 12 (`uint16`). -/
def getOneForZeroFee (packed : Nat) : Nat := packed / 4096 % 65536

/-- `calculateSwapFee(protocolFee, lpFee)`: `p + l − p·l / 10^6` on the masked operands
(`p & 0xfff`, `l & 0xffffff`), the result a `uint24`. -/
def calculateSwapFee (protocolFee lpFee : Nat) : Nat :=
  let p : Nat := protocolFee % 4096
  let l : Nat := lpFee % 2 ^ 24
  wrapU 256 (((p + l : Nat) : Int) - ((p * l / pipsDenominator : Nat) : Int)) % 2 ^ 24

end ProtocolFeeLibrary

namespace LPFeeLibrary

/-- `LPFeeLibrary.MAX_LP_FEE`. -/
def maxLPFee : Nat := 1000000

/-- `isOverride`: bit 22 of the fee returned by a before-swap callback. -/
def isOverride (fee : Nat) : Bool := fee &&& 0x400000 != 0

/-- `removeOverrideFlagAndValidate`: clear bit 22, then revert (`LPFeeTooLarge`) above 100%. -/
def removeOverrideFlagAndValidate (fee : Nat) : Option Nat :=
  let f := fee &&& 0xBFFFFF
  if f ≤ maxLPFee then some f else none

/-- `isDynamicFee`: the pool key's fee is exactly `0x800000`. -/
def isDynamicFee (fee : Nat) : Bool := fee == 0x800000

end LPFeeLibrary

/-! ### The fee in force and the protocol's part -/

/-- `Pool.swap`'s fees for direction `zeroForOne`: the protocol fee of that direction, the LP fee
(the before-callback's override when it carries the override flag, validated, and the stored
`slot0` LP fee otherwise), and the total `swapFee`. Reverts on an invalid override. -/
def swapFees (packedProtocolFee : Nat) (zeroForOne : Bool) (storedLpFee lpFeeOverride : Nat) :
    Option (Nat × Nat × Nat) :=
  let protocolFee :=
    if zeroForOne then ProtocolFeeLibrary.getZeroForOneFee packedProtocolFee
    else ProtocolFeeLibrary.getOneForZeroFee packedProtocolFee
  let lpFee :=
    if LPFeeLibrary.isOverride lpFeeOverride then
      LPFeeLibrary.removeOverrideFlagAndValidate lpFeeOverride
    else some storedLpFee
  lpFee.map fun l =>
    (protocolFee, l,
      if protocolFee = 0 then l else ProtocolFeeLibrary.calculateSwapFee protocolFee l)

/-- The protocol's part of a step's fee (`Pool.swap`, inside `unchecked`): the whole fee when
`swapFee = protocolFee` (the LP fee is zero), else `(amountIn + feeAmount) · protocolFee / 10^6`
with the sum and product wrapping. Zero when the protocol fee is zero. -/
def protocolPart (protocolFee swapFee amountIn feeAmount : Nat) : Nat :=
  if protocolFee = 0 then 0
  else if swapFee = protocolFee then feeAmount
  else mulW (addW amountIn feeAmount) protocolFee / ProtocolFeeLibrary.pipsDenominator

/-- The step's fee left to the positions: `feeAmount − delta`, unchecked. -/
def lpPart (protocolFee swapFee amountIn feeAmount : Nat) : Nat :=
  subW feeAmount (protocolPart protocolFee swapFee amountIn feeAmount)

end Blanc.CL
