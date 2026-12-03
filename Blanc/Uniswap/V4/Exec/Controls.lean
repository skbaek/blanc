import Blanc.Uniswap.V4.Exec.Cases
import Blanc.Uniswap.V4.Exec.Session1

/-!
# Controls: the comparisons bite

Each control replaces one definition by a deliberately wrong copy and compares the copy with the
same bytecode run; the control passes when the comparison **differs**. The module fails if a
control agrees.

1. **The goal's C1 control**: a v3-style exact-input step (the input recomputed from the price
   reached, the rest of the budget taken as fee) on appendix E8's input. Both steps charge 2 and
   pay 0; the v3 copy books a fee of 2 where v4 books 1, so the fee growth it predicts differs
   from the one the deployed manager stores.
2. **Rounding**: the charge for adding liquidity predicted with `principalDown` (rounded down)
   instead of `principalUp`, against session 1's returned delta.
3. **Layout**: the pool's `slot0` read at the mapping base 7 instead of 6.
4. **Credit keying**: a swap's credits keyed by the stored tick after each step instead of the one
   it starts in, against the growth inside each range on the end-on-tick case's leftward swap.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

/-- Run the first `n` actions of a case on the bytecode, returning the world before and after the
`n`-th and its returns. -/
def runPrefix (c : Case) (n : Nat) : Except String (World × World × List Bytes) := do
  let mut w := caseWorld
  let mut before := w
  let mut rets : List Bytes := []
  for a in c.acts.take n do
    before := w
    match runAct c.key w a with
    | .ok r post _ => w := nextTx post; rets := r
    | .reverted out => throw s!"{a.describe} reverted {Bytes.toHex out}"
    | .failed m => throw m
  return (before, w, rets)

/-- A v3-style exact-input step that does not reach its target: the price from the net budget,
then the input **recomputed from the price reached** (rounded up), and the fee the rest. -/
def v3StepExactIn (p L absRem feePips : Nat) (zeroForOne : Bool) : Option (Nat × Nat) := do
  let lessFee ← FullMath.mulDiv absRem (subW SwapMath.maxSwapFee feePips) SwapMath.maxSwapFee
  let next ← SqrtPriceMath.getNextSqrtPriceFromInput p L lessFee zeroForOne
  let amountIn ← if zeroForOne then SqrtPriceMath.getAmount0Delta next p L true
    else SqrtPriceMath.getAmount1Delta p next L true
  pure (amountIn, subW absRem amountIn)

#eval show IO Unit from do
  let mut rows : List Row := []
  -- 1. E8 with a v3-style step
  let (w, w', _) ← IO.ofExcept (runPrefix caseE8 3 |>.mapError IO.userError)
  let v := poolView w key60
  let (_, feeV3) := (v3StepExactIn v.sqrtPrice v.liquidity 2 3000 false).getD (0, 0)
  rows := rows ++ [row "CONTROL v3-style step on E8: fee growth 1"
    (feeGrowthGlobal w' key60 1) (addW (feeGrowthGlobal w key60 1) (growthCredit feeV3 v.liquidity))]
  -- 2. rounding: principalDown for an addition's charge
  let s ← IO.ofExcept (session initWorld ops1 |>.mapError IO.userError)
  let t0 := (TickMath.getTickAtSqrtPrice sqrtP1).getD 0
  let cd := wordAt s.rets[1]! 0
  rows := rows ++ [row "CONTROL principalDown as the addition's charge (side 0)"
    (-(balanceDeltaPart cd 0)) (principalDown 0 L1 lo1 hi1 sqrtP1 t0 : Int),
    row "CONTROL principalDown as the addition's charge (side 1)"
    (-(balanceDeltaPart cd 1)) (principalDown 1 L1 lo1 hi1 sqrtP1 t0 : Int)]
  -- 3. layout: slot0 at mapping base 7
  rows := rows ++ [row "CONTROL slot0 at base keccak(id ‖ 7)"
    (sload manager s.post (hashSlot (mapPre (wordOf key1.id) 7) 0)) (sload manager s.post (poolBase key1))]
  -- 4. credits keyed by the tick after each step
  let (w, w', _) ← IO.ofExcept (runPrefix caseEndOnTick 4 |>.mapError IO.userError)
  match swap (poolView w key60) ⟨-(10 ^ 30), true, P 0, 0⟩ with
  | .ok r =>
    let after := (r.credits.drop 1).map (·.tick) ++ [r.view.tick]
    let keyed := r.credits.zip after
    let ranges : List (Int × Int) := [(0, 600), (-600, 0)]
    for (lo, hi) in ranges do
      let byAfter := (keyed.filter fun (_, t) => decide (lo ≤ t ∧ t < hi)).foldl
        (fun acc (c, _) => addW acc c.growth.toNat) 0
      rows := rows ++ [row s!"CONTROL credits keyed after the step, [{lo}, {hi})"
        (subW (feeGrowthInsideAt w' key60 0 lo hi) (feeGrowthInsideAt w key60 0 lo hi)) byAfter]
  | _ => throw (IO.userError "control 4: the swap did not return")
  IO.println s!"== controls: {rows.length}, {(rows.filter (!·.ok)).length} bite"
  for r in rows do IO.println ((if r.ok then "AGREES (control failed) " else "bites ") ++ r.render)
  -- control 4 bites when at least one range differs
  let c4 := rows.filter (·.name.startsWith "CONTROL credits")
  let others := rows.filter (!·.name.startsWith "CONTROL credits")
  if others.any (·.ok) || c4.all (·.ok) then throw (IO.userError "a control agrees")

end Blanc.V4.Exec
