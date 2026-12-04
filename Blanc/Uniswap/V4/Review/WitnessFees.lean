import Blanc.Uniswap.V4.Review.Edited.WitnessHistory
import Blanc.Uniswap.V4.Review.FeesOwedProposed

/-!
# The fee statements' definitions, run on the executed witness (a sanity check, 2026-12-04)

`burnedHistory?` (`Exec/WitnessHistory.lean`, here through the copy `Edited/WitnessHistory.lean`,
which drops an unused heavy import) is a history executed by Jaune on the deployed
manager's bytes: the manager's creation; a pool with a hook (`afterAddLiquidity`, `beforeSwap`,
`afterSwap`), a position minted through a router, claims; a failing session, then a swap and a
second swap that reverts inside a swallowing contract; and the position burned.

This module evaluates the definitions of `FeeAccrualProposed.lean` and
`FeesOwedProposed.lean` on it and fails to build unless the two conclusions hold there. It
is evidence that the definitions decode and order what really ran; it proves nothing about other
histories.
-/

namespace Blanc.V4.Headline.WitnessFees

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.WitnessCopy Blanc.V4.Headline

def kind (op : PoolOp) : String :=
  let sel := calldataSelector op.call.message.context.calldata
  if sel = selSwap then "swap" else if sel = selDonate then "donate"
  else if sel = selModifyLiquidity then "modifyLiquidity" else "other"

#eval show IO Unit from do
  let hist ← IO.ofExcept (burnedHistory?.mapError IO.userError)
  IO.println s!"history: {hist.runs.length} blocks"
  -- the manager's storage at the end of the creation block
  match hist.runs[0]? with
  | some r =>
    let entries := (r.post.state.getStorage manager).toList.map fun (k, v) => (k.toNat, v.toNat)
    IO.println s!"manager storage at the end of block 0: {entries.length} slot(s), keys {entries.map (·.1)}; code is managerCode: {decide (r.post.state.getCode manager = managerCode)}"
    if entries.map (·.1) != [0] then throw (IO.userError "block 0 does not leave the manager fresh")
  | none => throw (IO.userError "no block 0")
  let ops := opsOnPool hist posW.key 0
  IO.println s!"operations on the pool after block 0: {ops.length}: {ops.map kind}"
  for side in [Side.token0, Side.token1] do
    IO.println s!"--- side {repr side}"
    for op in ops do
      let w := op.reads
      IO.println s!"  {kind op}: at the moment it reads the pool, liquidity {positionLiquidity w posW}, accrued growth {(accruedGrowth w posW side).toNat}, fees owed {feesOwed w posW side}{if decide (op.IsLiquidityCallOn posW) then s!", fees reported {op.feesReported side}" else ""}"
    -- clause 1: each liquidity call on the position reports the fees owed when it read the pool
    for op in ops do
      if decide (op.IsLiquidityCallOn posW) then
        if op.feesReported side != (feesOwed op.reads posW side : Int) then
          throw (IO.userError "clause 1 fails: fees reported differ from fees owed")
    -- clause 2: from each operation to the next, while the position holds liquidity
    let mut checked := 0
    for (op, next) in ops.zip ops.tail do
      if 0 < positionLiquidity next.reads posW then
        match accruedGrowthAfter posW side op (accruedGrowth op.reads posW side) with
        | .ok a =>
          if a != accruedGrowth next.reads posW side then
            throw (IO.userError s!"clause 2 fails after a {kind op}")
          checked := checked + 1
        | _ => throw (IO.userError s!"clause 2: the credits of a {kind op} are not ok")
    IO.println s!"  clause 1 holds at each liquidity call on the position; clause 2 holds at the {checked} consecutive pair(s) where it holds liquidity"
    -- fee accrual between the ends of blocks 1 and 3
    match creditsAfter hist posW.key side 1 3, hist.runs[1]?, hist.runs[3]? with
    | .ok cs, some r1, some r3 =>
      let inRange := cs.filter (isInRange posW)
      let before := growthInsideAfter r1 posW side
      let after := growthInsideAfter r3 posW side
      IO.println s!"  accrual, blocks 2 to 3: {cs.length} credit(s), {inRange.length} in range; growth inside {before.toNat} -> {after.toNat}; credited {(totalGrowth inRange).toNat}"
      if after != before + totalGrowth inRange then throw (IO.userError "growth inside differs from the credits")
    | _, _, _ => throw (IO.userError "accrual: credits not ok, or a block is missing")
  IO.println "== both fee statements hold on the witness"

end Blanc.V4.Headline.WitnessFees
