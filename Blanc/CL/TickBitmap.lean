import Blanc.CL.Width

/-!
# `TickBitmap` and `BitMath` (v4-core `v4.0.0`): integer specification

`TickBitmap.nextInitializedTickWithinOneWord`, which a swap uses to find the next tick it may
cross, over a bitmap given as a function from word positions (`int16`) to `uint256` words.
`int24` arithmetic that the contract leaves unchecked wraps (`wrapI 24`); `sdiv`/`smod` round
toward zero (`Int.tdiv`, `Int.tmod`), as the EVM does.

`BitMath.mostSignificantBit` is `Nat.log2` (proved on words by the spike, `msbW_toNat`);
`BitMath.leastSignificantBit` is the index of the lowest set bit, `lsb`. Both revert on zero in
the contract; the callers here only apply them to nonzero words.
-/

namespace Blanc.CL

namespace BitMath

/-- The index of the lowest set bit, looking at most `n` bits up. -/
def lsbGo : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => if x % 2 = 1 then 0 else lsbGo n (x / 2) + 1

/-- `BitMath.leastSignificantBit` on a nonzero word. -/
def lsb (x : Nat) : Nat := lsbGo 256 x

/-- `BitMath.mostSignificantBit` on a nonzero word. -/
def msb (x : Nat) : Nat := Nat.log2 x

end BitMath

namespace TickBitmap

/-- `TickBitmap.compress`: `sdiv(tick, spacing) − slt(smod(tick, spacing), 0)`, the floor of
`tick / spacing` for a positive spacing. -/
def compress (tick spacing : Int) : Int :=
  Int.tdiv tick spacing - if Int.tmod tick spacing < 0 then 1 else 0

/-- `TickBitmap.position`: `(sar(8, tick), and(tick, 0xff))`. -/
def position (t : Int) : Int × Nat := (t >>> 8, (t % 256).toNat)

/-- `TickBitmap.nextInitializedTickWithinOneWord(tick, tickSpacing, lte)`: the next
initialised tick at or below (`lte`) or strictly above `tick` within one bitmap word, or the
word's last tick in that direction, with whether it is initialised. -/
def nextInitializedTickWithinOneWord (bitmap : Int → Nat) (tick spacing : Int) (lte : Bool) :
    Int × Bool :=
  let compressed := compress tick spacing
  if lte then
    let (wordPos, bitPos) := position compressed
    let mask := 2 ^ (bitPos + 1) - 1            -- `type(uint256).max >> (255 - bitPos)`
    let masked := bitmap wordPos &&& mask
    let initialized : Bool := masked != 0
    let off : Int := if initialized then (bitPos - BitMath.msb masked : Nat) else bitPos
    (wrapI 24 (wrapI 24 (compressed - off) * spacing), initialized)
  else
    let c := wrapI 24 (compressed + 1)
    let (wordPos, bitPos) := position c
    let mask := 2 ^ 256 - 2 ^ bitPos             -- `~((1 << bitPos) - 1)`
    let masked := bitmap wordPos &&& mask
    let initialized : Bool := masked != 0
    let off : Int := if initialized then (BitMath.lsb masked - bitPos : Nat) else (255 - bitPos : Nat)
    (wrapI 24 (wrapI 24 (c + off) * spacing), initialized)

end TickBitmap

end Blanc.CL
