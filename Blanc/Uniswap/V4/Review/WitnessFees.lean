import Blanc.Uniswap.V4.Review.Edited.WitnessHistory
import Blanc.Uniswap.V4.Review.FeesCollectedProposed

/-!
# The fee statements' definitions, run on the executed witness (a sanity check, 2026-12-04)

`burnedHistory?` (`Exec/WitnessHistory.lean`, here through the copy `Edited/WitnessHistory.lean`,
which drops an unused heavy import) is a history executed by Jaune on the deployed
manager's bytes: the manager's creation; a pool with a hook (`afterAddLiquidity`, `beforeSwap`,
`afterSwap`), a position minted through a router, claims; a failing session, then a swap and a
second swap that reverts inside a swallowing contract; and the position burned.

This module evaluates the definitions of `FeeAccrualProposed.lean` and
`FeesCollectedProposed.lean` on it and fails to build unless the two conclusions hold there. It
is evidence that the definitions decode and order what really ran; it proves nothing about other
histories.
-/

namespace Blanc.V4.Headline.WitnessFees

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Exec Blanc.V4.WitnessCopy Blanc.V4.Headline

def describe : FeeEvent → String
  | .earned credits =>
    s!"earned: {credits.length} credit(s), ticks {credits.map (·.tick)}, growths {credits.map (·.growth.toNat)}"
  | .collected c => s!"collected: liquidity before {c.liquidityBefore}, fees reported {c.feesReported}"

def nonEmpty : FeeEvent → Bool
  | .earned [] => false
  | _ => true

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
  for side in [Side.token0, Side.token1] do
    IO.println s!"--- side {repr side}"
    -- the fees a position collects
    match feeTimeline hist posW side 0 with
    | .ok events =>
      IO.println s!"timeline: {events.length} events, of which {(events.filter nonEmpty).length} are credits or collections"
      for e in events.filter nonEmpty do IO.println s!"  {describe e}"
      let pairs := collectionsWithGrowth posW 0 events
      if pairs.length != 2 then throw (IO.userError s!"expected 2 collections (mint, burn), found {pairs.length}")
      for (c, growth) in pairs do
        let expected : Nat := c.liquidityBefore * growth.toNat / 2 ^ 128
        IO.println s!"  collection: liquidity before {c.liquidityBefore}, growth since the last {growth.toNat}, expected fees {expected}, reported {c.feesReported}"
        if c.feesReported != (expected : Int) then throw (IO.userError "fees reported differ from the formula")
    | .revert => throw (IO.userError "timeline: revert")
    | .outOfFuel => throw (IO.userError "timeline: out of fuel")
    -- fee accrual between the ends of blocks 1 and 3
    match creditsAfter hist posW.key side 1 3, hist.runs[1]?, hist.runs[3]? with
    | .ok cs, some r1, some r3 =>
      let inRange := cs.filter (isInRange posW)
      let before := growthInsideAfter r1 posW side
      let after := growthInsideAfter r3 posW side
      IO.println s!"accrual, blocks 2 to 3: {cs.length} credit(s), {inRange.length} in range; growth inside {before.toNat} -> {after.toNat}; credited {(totalGrowth inRange).toNat}"
      if after != before + totalGrowth inRange then throw (IO.userError "growth inside differs from the credits")
    | _, _, _ => throw (IO.userError "accrual: credits not ok, or a block is missing")
  IO.println "== both fee conclusions hold on the witness"

end Blanc.V4.Headline.WitnessFees
