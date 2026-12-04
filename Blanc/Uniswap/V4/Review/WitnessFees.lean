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

def kind : Moment → String
  | .blockEnd _ => "block end"
  | .op op =>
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
  let moments := momentsOnPool hist posW.key 0
  IO.println s!"moments of the pool from the end of block 0: {moments.length}: {moments.map kind}"
  IO.println s!"positions on the pool: {(positionsOn moments).card}"
  -- clause 1: the position's liquidity is what its own liquidity calls asked for
  for (m, i) in moments.zipIdx do
    if (positionLiquidity m.world posW : Int) != replayedLiquidity moments posW i then
      throw (IO.userError s!"clause 1 fails at moment {i} ({kind m})")
  IO.println "clause 1 holds at every moment"
  -- the positions' view against the stored books, at every operation (a check of the view's
  -- definition on real data: the theorem implies they agree)
  for (m, i) in moments.zipIdx do
    match m with
    | .op op =>
      let stored := poolView op.reads posW.key
      let built := positionsView moments i op.reads posW.key
      let ticks := [loW, hiW, 0, 60, -60, 300]
      let words : List Int := [-3, -2, -1, 0, 1, 2]
      let sameNet := ticks.all fun t => (stored.ticks t).liquidityNet == (built.ticks t).liquidityNet
      let sameGross := ticks.all fun t => (stored.ticks t).liquidityGross == (built.ticks t).liquidityGross
      let sameBitmap := words.all fun wd => stored.bitmap wd == built.bitmap wd
      IO.println s!"  moment {i} ({kind m}): active liquidity stored {stored.liquidity}, from the positions {built.liquidity}; net, gross at {ticks.length} ticks and bitmap at {words.length} words agree: {sameNet && sameGross && sameBitmap}"
      if !(stored.liquidity == built.liquidity && sameNet && sameGross && sameBitmap) then
        throw (IO.userError "the positions' view differs from the stored books")
    | .blockEnd _ => pure ()
  for side in [Side.token0, Side.token1] do
    IO.println s!"--- side {repr side}"
    for (m, i) in moments.zipIdx do
      let w := m.world
      let report := match m with
        | .op op => if decide (op.IsLiquidityCallOn posW) then s!", fees reported {op.feesReported side}" else ""
        | .blockEnd _ => ""
      IO.println s!"  {i} {kind m}: liquidity {positionLiquidity w posW}, accrued growth {(accruedGrowth w posW side).toNat}, fees owed {feesOwed w posW side}{report}"
    -- clause 2: each liquidity call on the position reports the fees owed when it read the pool
    for m in moments do
      match m with
      | .op op =>
        if decide (op.IsLiquidityCallOn posW) then
          if op.feesReported side != some (feesOwed op.reads posW side : Int) then
            throw (IO.userError "clause 2 fails: fees reported differ from fees owed")
      | .blockEnd _ => pure ()
    -- clause 3: from each moment to the next, while the position holds liquidity
    let mut checked := 0
    for ((m, next), i) in (moments.zip moments.tail).zipIdx do
      if 0 < positionLiquidity next.world posW then
        match accruedGrowthAfter moments i posW side m (accruedGrowth m.world posW side) with
        | .ok a =>
          if a != accruedGrowth next.world posW side then
            throw (IO.userError s!"clause 3 fails after moment {i} ({kind m})")
          checked := checked + 1
        | _ => throw (IO.userError s!"clause 3: the credits at moment {i} are not ok")
    IO.println s!"  clause 2 holds at each liquidity call on the position; clause 3 holds at the {checked} consecutive pair(s) where it holds liquidity"
    -- fee accrual between the ends of blocks 1 and 3 (the internal step)
    match creditsAfter hist posW.key side 1 3, hist.runs[1]?, hist.runs[3]? with
    | .ok cs, some r1, some r3 =>
      let inRange := cs.filter (isInRange posW)
      let before := growthInsideAfter r1 posW side
      let after := growthInsideAfter r3 posW side
      IO.println s!"  fee accrual, blocks 2 to 3: {cs.length} credit(s), {inRange.length} in range; growth inside {before.toNat} -> {after.toNat}; credited {(totalGrowth inRange).toNat}"
      if after != before + totalGrowth inRange then throw (IO.userError "growth inside differs from the credits")
    | _, _, _ => throw (IO.userError "accrual: credits not ok, or a block is missing")
  IO.println "== the fee statements hold on the witness"

end Blanc.V4.Headline.WitnessFees
