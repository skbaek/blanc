import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniswap `TickMath` (v4-core `v4.0.0`): integer specification

The two functions of `src/libraries/TickMath.sol` at v4-core `v4.0.0`, written over unbounded
naturals and integers: `sqrtPriceAtTick` (`getSqrtPriceAtTick`) and `tickAtSqrtPrice`
(`getTickAtSqrtPrice`). Every operation is the contract's operation on its value; where the
contract works on 256-bit words, `Blanc.CL.TickMathWord` gives the word-level transcription and
proves it equal to these on the contract's domain.

* The forward function multiplies, for every set bit `i` of `|tick|`, a Q128.128 register by the
  constant `tickConsts[i]` and shifts right by 128 (`ratioAtAbs`), inverts for positive ticks
  (`(2^256 - 1) / ratio`), and divides by `2^32` rounding up.
* The inverse normalises `p * 2^32` to a 128-bit register, extracts fourteen fractional bits of
  the base-two logarithm by repeated squaring (`logBits`), scales by the constant `logScale`,
  forms the two candidates `tickLow` and `tickHigh`, and picks between them with one forward
  evaluation.
-/

namespace Blanc.CL.TickMath

/-- `2^128`, the Q128.128 unit. -/
def q128 : Nat := 340282366920938463463374607431768211456

theorem q128_eq : q128 = 2 ^ 128 := rfl

/-- `type(uint256).max`. -/
def u256Max : Nat := 2 ^ 256 - 1

/-- `MAX_TICK`; `MIN_TICK = -MAX_TICK`. -/
def maxTick : Nat := 887272

/-- `MIN_SQRT_PRICE = getSqrtPriceAtTick(MIN_TICK)`. -/
def minSqrtPrice : Nat := 4295128739

/-- `MAX_SQRT_PRICE = getSqrtPriceAtTick(MAX_TICK)`. -/
def maxSqrtPrice : Nat := 1461446703485210103287273052203988822378723970342

/-- The twenty constants of `getSqrtPriceAtTick`, index `i` for bit `i` of `|tick|`
(`2^128 / sqrt(1.0001)^(2^i)`, rounded). Bit 0's constant is the one the contract selects with
`xor`/`mul`/`and` instead of a multiplication; starting the register at `2^128` and multiplying
gives the same value (`mulShr_q128`). -/
def tickConsts : List Nat :=
  [0xfffcb933bd6fad37aa2d162d1a594001, 0xfff97272373d413259a46990580e213a,
   0xfff2e50f5f656932ef12357cf3c7fdcc, 0xffe5caca7e10e4e61c3624eaa0941cd0,
   0xffcb9843d60f6159c9db58835c926644, 0xff973b41fa98c081472e6896dfb254c0,
   0xff2ea16466c96a3843ec78b326b52861, 0xfe5dee046a99a2a811c461f1969c3053,
   0xfcbe86c7900a88aedcffc83b479aa3a4, 0xf987a7253ac413176f2b074cf7815e54,
   0xf3392b0822b70005940c7a398e4b70f3, 0xe7159475a2c29b7443b29c7fa6e889d9,
   0xd097f3bdfd2022b8845ad8f792aa5825, 0xa9f746462d870fdf8a65dc1f90e061e5,
   0x70d869a156d2a1b890bb3df62baf32f7, 0x31be135f97d08fd981231505542fcfa6,
   0x9aa508b5b7a84e1c677de54f3e99bc9, 0x5d6af8dedb81196699c329225ee604,
   0x2216e584f5fa1ea926041bedfe98, 0x48a170391f7dc42444e8fa2]

/-- `(x * c) >> 128`. -/
def mulShr (x c : Nat) : Nat := x * c / q128

/-- The register after the bits of `a` meet the constants `cs`, lowest bit first. -/
def ratioGo : List Nat → Nat → Nat → Nat
  | [], _, x => x
  | c :: cs, a, x => ratioGo cs (a / 2) (if a % 2 = 1 then mulShr x c else x)

/-- The Q128.128 ratio `2^128 / sqrt(1.0001)^a` as the contract computes it, for `a = |tick|`. -/
def ratioAtAbs (a : Nat) : Nat := ratioGo tickConsts a q128

/-- `getSqrtPriceAtTick` on its domain `|t| ≤ maxTick` (it reverts outside it). -/
def sqrtPriceAtTick (t : Int) : Nat :=
  if 0 < t then (u256Max / ratioAtAbs t.natAbs + 4294967295) / 4294967296
  else (ratioAtAbs t.natAbs + 4294967295) / 4294967296

/-! ## The inverse -/

/-- The register the logarithm loop starts from: `p * 2^32` shifted so that its top bit is bit
127 (`msb` is the index of its top bit). -/
def normReg (price msb : Nat) : Nat :=
  if 128 ≤ msb then price / 2 ^ (msb - 127) else price * 2 ^ (127 - msb)

/-- The fractional bits of the logarithm: `n` squaring steps from register `r`; the step with
`k` steps after it emits its bit at weight `2^(50 + k)`. Each step is
`r := (r * r) >> 127; f := r >> 128; log_2 |= f << (50 + k); r := r >> f`. -/
def logBits : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, r =>
      let r2 := r * r / 2 ^ 127
      let f := r2 / 2 ^ 128
      f * 2 ^ (50 + n) + logBits n (r2 / 2 ^ f)

/-- `log_2`, the Q64.64 base-two logarithm of `p / 2^96` the contract computes. -/
def log2Q64 (p : Nat) : Int :=
  ((Nat.log2 (p * 2 ^ 32) : Int) - 128) * 2 ^ 64 +
    (logBits 14 (normReg (p * 2 ^ 32) (Nat.log2 (p * 2 ^ 32))) : Int)

/-- `255738958999603826347141`, the factor taking `log_2` to `log_sqrt10001` (Q22.128). -/
def logScale : Int := 255738958999603826347141

/-- The offset of `tickLow`. -/
def lowOffset : Int := 3402992956809132418596140100660247210

/-- The offset of `tickHi`. -/
def highOffset : Int := 291339464771989622907027621153398088495

/-- `tickLow = (log_sqrt10001 - lowOffset) >> 128` (arithmetic shift). -/
def tickLow (p : Nat) : Int := (log2Q64 p * logScale - lowOffset) >>> 128

/-- `tickHi = (log_sqrt10001 + highOffset) >> 128` (arithmetic shift). -/
def tickHigh (p : Nat) : Int := (log2Q64 p * logScale + highOffset) >>> 128

/-- `getTickAtSqrtPrice` on its domain `minSqrtPrice ≤ p < maxSqrtPrice`. -/
def tickAtSqrtPrice (p : Nat) : Int :=
  if tickLow p = tickHigh p then tickLow p
  else if sqrtPriceAtTick (tickHigh p) ≤ p then tickHigh p else tickLow p

end Blanc.CL.TickMath
