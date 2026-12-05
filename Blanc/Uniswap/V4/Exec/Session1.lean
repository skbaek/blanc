import Blanc.Uniswap.V4.Exec.Harness

/-!
# Item 1: one whole session on the deployed bytes

From `initWorld` (the manager as created, the router, the token), one session: `initialize` an
ether/token pool (fee 3000, spacing 60, no hook) at a price strictly inside tick 1000's interval,
`modifyLiquidity` adding `10^18` to `[-600, 1200)` with salt 0, then the settlement the dry run
asks for (`settle` with value for ether; `sync`, `transfer`, `settle` for the token), and the
lock. Every manager storage word the session writes is named by the layout and compared, raw and
through the readers, with the value the C1 definitions give; the returned deltas are compared
with `modifyLiquidityDelta` and `principalUp`; the transient words and the balances at the end.
The module fails to build if any comparison differs.
-/

namespace Blanc.V4.Exec

open Jaune Blanc.V4 Blanc.Chain Blanc.CL

def key1 : PoolKey := ⟨0, token, 3000, tickIx 60, 0⟩
def sqrtP1 : Nat := TickMath.sqrtPriceAtTick 1000 + 12345
def lo1 : Int := -600
def hi1 : Int := 1200
def L1 : Nat := 10 ^ 18
def pos1 : Pos := ⟨key1, router, tickIx lo1, tickIx hi1, 0⟩

def ops1 : List Op :=
  [mgr (callInitialize key1 sqrtP1), mgr (callModify key1 lo1 hi1 L1 0) (delta := true)]

/-- The packed `slot0` word: price, tick (int24), protocol fee, LP fee. -/
def packSlot0 (p : Nat) (t : Int) (pf lp : Nat) : Nat :=
  p + wrapU 24 t * 2 ^ 160 + pf * 2 ^ 184 + lp * 2 ^ 208

/-- The packed first word of a tick record: gross liquidity, net liquidity (int128) above it. -/
def packTick (gross : Nat) (net : Int) : Nat := gross + wrapU 128 net * 2 ^ 128

def bitOf (t spacing : Int) : Int × Nat := TickBitmap.position (TickBitmap.compress t spacing)

#eval show IO Unit from do
  let s ← IO.ofExcept (session initWorld ops1 |>.mapError IO.userError)
  let w := s.post
  let t0 := (TickMath.getTickAtSqrtPrice sqrtP1).getD 0
  let (d0, d1) := (modifyLiquidityDelta t0 lo1 hi1 sqrtP1 L1).getD (0, 0)
  let active := (modifyLiquidityActive t0 lo1 hi1 0 L1).getD 0
  let ret := s.rets
  let callerDelta := wordAt (ret[1]!) 0
  let feesAccrued := wordAt (ret[1]!) 32
  let (wpLo, bLo) := bitOf lo1 60
  let (wpHi, bHi) := bitOf hi1 60
  let names := namedSlots key1 [lo1, hi1] [wpLo, wpHi] [pos1]
  let writes := nameWrites names (managerWrites initWorld w)
  IO.println s!"session 1: {s.ops.length} calls, frame gas {s.gasUsed}, {writes.length} storage words written"
  for (n, slot, b, a) in writes do
    IO.println s!"  write {n} @ {slot}: {b} -> {a}"
  IO.println s!"  returned: {ret.map Bytes.toHex}"
  let slotWord (n : String) : Nat := sload manager w ((names.find? (·.1 = n)).map (·.2) |>.getD 0)
  let bitmapExpected (wp : Int) : Nat :=
    (if wpLo = wp then 2 ^ bLo else 0) + (if wpHi = wp ∧ (wpHi, bHi) ≠ (wpLo, bLo) then 2 ^ bHi else 0)
  report "session 1 (initialize, add liquidity, settle, lock)" [
    -- the returns
    row "initialize returns the tick" (wrapI 256 (wordAt ret[0]! 0)) t0,
    row "callerDelta.amount0 = modifyLiquidityDelta.1" (balanceDeltaPart callerDelta 0) d0,
    row "callerDelta.amount1 = modifyLiquidityDelta.2" (balanceDeltaPart callerDelta 1) d1,
    row "-callerDelta.amount0 = principalUp 0" (-(balanceDeltaPart callerDelta 0))
      (principalUp 0 L1 lo1 hi1 sqrtP1 t0 : Int),
    row "-callerDelta.amount1 = principalUp 1" (-(balanceDeltaPart callerDelta 1))
      (principalUp 1 L1 lo1 hi1 sqrtP1 t0 : Int),
    row "feesAccrued = 0" feesAccrued 0,
    row "settle (token) returns the amount paid" (wordAt ret[4]! 0) d1.natAbs,
    row "settle (ether) returns the amount paid" (wordAt ret[5]! 0) d0.natAbs,
    -- every write is one the layout names
    row "writes the layout does not name" ((writes.filter (·.1 = "?")).map (·.2.1)) ([] : List Nat),
    -- the words, raw
    row "slot0 word" (slotWord "slot0") (packSlot0 sqrtP1 t0 0 3000),
    row "liquidity word" (slotWord "liquidity") active,
    row "feeGrowthGlobal0 word" (slotWord "feeGrowthGlobal0") 0,
    row "feeGrowthGlobal1 word" (slotWord "feeGrowthGlobal1") 0,
    row s!"ticks[{lo1}] word 0" (slotWord s!"ticks[{lo1}].liquidity") (packTick L1 L1),
    row s!"ticks[{hi1}] word 0" (slotWord s!"ticks[{hi1}].liquidity") (packTick L1 (-L1)),
    row s!"tickBitmap[{wpLo}]" (slotWord s!"tickBitmap[{wpLo}]") (bitmapExpected wpLo),
    row s!"tickBitmap[{wpHi}]" (slotWord s!"tickBitmap[{wpHi}]") (bitmapExpected wpHi),
    row "position word 0" (slotWord s!"position[{lo1},{hi1},0].liquidity") L1,
    -- the readers
    row "sqrtPrice" (sqrtPrice w key1) sqrtP1,
    row "tick = getTickAtSqrtPrice" (tick w key1) t0,
    row "protocolFee" (protocolFee w key1) 0,
    row "lpFee" (lpFee w key1) 3000,
    row "liquidity = modifyLiquidityActive" (liquidity w key1) active,
    row "feeGrowthGlobal 0" (feeGrowthGlobal w key1 0) 0,
    row "feeGrowthGlobal 1" (feeGrowthGlobal w key1 1) 0,
    row s!"tickInfo {lo1}" (reprStr (tickInfo w key1 lo1))
      (reprStr (TickInfo.mk L1 L1 (initOutside true lo1 t0 0 0) (initOutside true lo1 t0 0 0))),
    row s!"tickInfo {hi1}" (reprStr (tickInfo w key1 hi1))
      (reprStr (TickInfo.mk L1 (-L1) (initOutside true hi1 t0 0 0) (initOutside true hi1 t0 0 0))),
    row "positionLiquidity" (positionLiquidity w pos1) L1,
    row "positionLast 0" (positionLast w pos1 0) 0,
    row "positionLast 1" (positionLast w pos1 1) 0,
    row "feeGrowthInside 0" (feeGrowthInsideAt w key1 0 lo1 hi1) 0,
    row "claim (ether) = principalDown 0" (owedToPosition w 0 pos1) (principalDown 0 L1 lo1 hi1 sqrtP1 t0),
    row "claim (token) = principalDown 1" (owedToPosition w token pos1) (principalDown 1 L1 lo1 hi1 sqrtP1 t0),
    -- the end of the session
    row "locked (unlocked slot 0)" (tload manager w unlockedSlot) 0,
    row "nonzero delta count" (deltaCount w) 0,
    row "router's ether delta" (delta w router 0) 0,
    row "router's token delta" (delta w router token) 0,
    row "synced currency cleared" (syncedCurrency w).toU256.toNat 0,
    -- the balances
    row "manager ether = principalUp 0" (etherOf w manager) (principalUp 0 L1 lo1 hi1 sqrtP1 t0),
    row "manager token = principalUp 1" (tokenOf w manager) (principalUp 1 L1 lo1 hi1 sqrtP1 t0),
    row "router ether paid" (routerFunds - etherOf w router) d0.natAbs,
    row "router token paid" (routerFunds - tokenOf w router) d1.natAbs]

end Blanc.V4.Exec
