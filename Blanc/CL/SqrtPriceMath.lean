import Blanc.CL.FullMath
import Blanc.CL.TickMathRevert

/-!
# `SqrtPriceMath` (v4-core `v4.0.0`): integer specification

`src/libraries/SqrtPriceMath.sol`, function by function, over the contract's values: prices are
`uint160` Q64.96 square-root prices, liquidity is `uint128`, amounts are `uint256`, signed
liquidity is `int128`. Arguments are values of their Solidity types; the definitions do not mask
them, and the theorems state the ranges they need. A revert is `none`.

Where the contract's code wraps (`unchecked` products and sums), the definition wraps
(`mulW`, `addW`); where it truncates (`uint160(...)`), the definition reduces modulo `2^160`;
where it uses EVM `div` (`UnsafeMath`), a zero divisor gives `0`; where it uses Solidity's
checked `/` or `+`, `SafeCast`, or an explicit check, the definition reverts.

The closed forms: `getAmount0Delta` is `⌊L·2^96·(B−A) / (B·A)⌋` rounded down and the ceiling of
that quotient rounded up (`getAmount0Delta_down_eq`, `getAmount0Delta_up_eq`);
`getAmount1Delta` is `⌊L·(B−A)/2^96⌋`, plus one when rounding up and inexact.
-/

namespace Blanc.CL

open Jaune

namespace SqrtPriceMath

/-- `FixedPoint96.Q96`. -/
def q96 : Nat := 2 ^ 96

/-- `getNextSqrtPriceFromAmount0RoundingUp(sqrtPX96, liquidity, amount, add)`. -/
def getNextSqrtPriceFromAmount0RoundingUp (p L amount : Nat) (add : Bool) : Option Nat :=
  if amount = 0 then some p else
  let numerator1 := L * 2 ^ 96
  let product := mulW amount p
  if add then
    -- the `unchecked` fast path: the product did not wrap and the sum did not wrap
    if product / amount = p ∧ numerator1 ≤ addW numerator1 product then
      (FullMath.mulDivRoundingUp numerator1 p (addW numerator1 product)).map (· % 2 ^ 160)
    else
      -- `divRoundingUp(numerator1, (numerator1 / sqrtPX96) + amount)`, checked `/` and `+`,
      -- then `uint160(...)`
      match solDiv numerator1 p with
      | none => none
      | some q =>
        match checkedAddW q amount with
        | none => none
        | some den => some (UnsafeMath.divRoundingUp numerator1 den % 2 ^ 160)
  else
    -- revert `PriceOverflow` unless the product did not wrap and `numerator1 > product`
    if product / amount = p ∧ product < numerator1 then
      match FullMath.mulDivRoundingUp numerator1 p (numerator1 - product) with
      | none => none
      | some r => toUint160 r
    else none

/-- `getNextSqrtPriceFromAmount1RoundingDown(sqrtPX96, liquidity, amount, add)`. -/
def getNextSqrtPriceFromAmount1RoundingDown (p L amount : Nat) (add : Bool) : Option Nat :=
  if add then
    let quotient :=
      if amount ≤ 2 ^ 160 - 1 then solDiv (amount * 2 ^ 96) L
      else FullMath.mulDiv amount q96 L
    match quotient with
    | none => none
    | some q =>
      match checkedAddW p q with
      | none => none
      | some s => toUint160 s
  else
    let quotient :=
      if amount ≤ 2 ^ 160 - 1 then some (UnsafeMath.divRoundingUp (amount * 2 ^ 96) L)
      else FullMath.mulDivRoundingUp amount q96 L
    match quotient with
    | none => none
    | some q => if q < p then some (p - q) else none   -- revert `NotEnoughLiquidity`

/-- `getNextSqrtPriceFromInput`: reverts on a zero price or liquidity. -/
def getNextSqrtPriceFromInput (p L amountIn : Nat) (zeroForOne : Bool) : Option Nat :=
  if p = 0 ∨ L = 0 then none
  else if zeroForOne then getNextSqrtPriceFromAmount0RoundingUp p L amountIn true
  else getNextSqrtPriceFromAmount1RoundingDown p L amountIn true

/-- `getNextSqrtPriceFromOutput`: reverts on a zero price or liquidity. -/
def getNextSqrtPriceFromOutput (p L amountOut : Nat) (zeroForOne : Bool) : Option Nat :=
  if p = 0 ∨ L = 0 then none
  else if zeroForOne then getNextSqrtPriceFromAmount1RoundingDown p L amountOut false
  else getNextSqrtPriceFromAmount0RoundingUp p L amountOut false

/-- `getAmount0Delta(sqrtPriceAX96, sqrtPriceBX96, liquidity, roundUp)`: the prices are sorted
first; a zero lower price reverts (`InvalidPrice`). -/
def getAmount0Delta (a b L : Nat) (roundUp : Bool) : Option Nat :=
  let A := min a b
  let B := max a b
  if A = 0 then none else
  let numerator1 := L * 2 ^ 96
  let numerator2 := B - A
  if roundUp then
    (FullMath.mulDivRoundingUp numerator1 numerator2 B).map (UnsafeMath.divRoundingUp · A)
  else
    (FullMath.mulDiv numerator1 numerator2 B).map (· / A)   -- checked `/`, and `A ≠ 0`

/-- `absDiff(a, b)`: `|a − b|` (the assembly's `mask ^ (diff + mask)`). -/
def absDiff (a b : Nat) : Nat := ((a : Int) - b).natAbs

/-- `getAmount1Delta(sqrtPriceAX96, sqrtPriceBX96, liquidity, roundUp)`: `mulDiv(L, |B − A|,
2^96)`, plus `gt(mulmod(...), 0) and roundUp` added with EVM `add`. -/
def getAmount1Delta (a b L : Nat) (roundUp : Bool) : Option Nat :=
  (FullMath.mulDiv L (absDiff a b) q96).map fun r =>
    addW r (if L * absDiff a b % q96 > 0 ∧ roundUp then 1 else 0)

/-- The signed `getAmount0Delta(sqrtPriceAX96, sqrtPriceBX96, int128 liquidity)`: a removal
(`liquidity < 0`) is the amount rounded down, positive; an addition is the amount rounded up,
negated; each through `toInt256`. -/
def getAmount0DeltaSigned (a b : Nat) (liquidity : Int) : Option Int :=
  if liquidity < 0 then (getAmount0Delta a b liquidity.natAbs false).bind toInt256
  else ((getAmount0Delta a b liquidity.natAbs true).bind toInt256).map (- ·)

/-- The signed `getAmount1Delta`, as `getAmount0DeltaSigned`. -/
def getAmount1DeltaSigned (a b : Nat) (liquidity : Int) : Option Int :=
  if liquidity < 0 then (getAmount1Delta a b liquidity.natAbs false).bind toInt256
  else ((getAmount1Delta a b liquidity.natAbs true).bind toInt256).map (- ·)

/-! ### Closed forms and rounding direction -/

/-- The token-0 amount rounded down, as one floor: `⌊L·2^96·(B−A) / (B·A)⌋` (`A ≤ B`). -/
def amount0Floor (L A B : Nat) : Nat := L * 2 ^ 96 * (B - A) / (B * A)

/-- The token-0 amount rounded up: the contract's two ceilings in turn. -/
def amount0Ceil (L A B : Nat) : Nat := ceilDiv (ceilDiv (L * 2 ^ 96 * (B - A)) B) A

/-- The token-1 amount rounded down, `⌊L·(B−A)/2^96⌋`. -/
def amount1Floor (L A B : Nat) : Nat := L * (B - A) / 2 ^ 96

/-- The token-1 amount rounded up, `⌈L·(B−A)/2^96⌉`. -/
def amount1Ceil (L A B : Nat) : Nat := ceilDiv (L * (B - A)) (2 ^ 96)

theorem amount0_quot_lt {L A B : Nat} (hL : L < 2 ^ 128) :
    L * 2 ^ 96 * (B - A) / B < 2 ^ 224 := by
  have h1 : L * 2 ^ 96 * (B - A) / B ≤ L * 2 ^ 96 := by
    apply Nat.div_le_of_le_mul
    calc L * 2 ^ 96 * (B - A) ≤ L * 2 ^ 96 * B := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      _ = B * (L * 2 ^ 96) := Nat.mul_comm _ _
  have h2 : L * 2 ^ 96 < 2 ^ 224 := by
    calc L * 2 ^ 96 < 2 ^ 128 * 2 ^ 96 := Nat.mul_lt_mul_of_pos_right hL (Nat.two_pow_pos 96)
      _ = 2 ^ 224 := by rw [← Nat.pow_add]
  omega

/-- Rounded down, `getAmount0Delta` is the single floor `amount0Floor` and never reverts on a
positive lower price. -/
theorem getAmount0Delta_down_eq {a b L : Nat} (hL : L < 2 ^ 128) (hA : 0 < min a b) :
    getAmount0Delta a b L false = some (amount0Floor L (min a b) (max a b)) := by
  have hB : 0 < max a b := Nat.lt_of_lt_of_le hA (by omega)
  have hAB : min a b ≤ max a b := by omega
  unfold getAmount0Delta
  simp only [Nat.ne_of_gt hA, ite_false, Bool.false_eq_true]
  rw [FullMath.mulDiv_of_cond (Nat.ne_of_gt hB)
    (Nat.lt_trans (amount0_quot_lt (A := min a b) (B := max a b) hL) (by norm_num only))]
  simp only [Option.map_some, amount0Floor, Nat.div_div_eq_div_mul]

/-- Rounded up, `getAmount0Delta` is `amount0Ceil` and never reverts on a positive lower price. -/
theorem getAmount0Delta_up_eq {a b L : Nat} (hL : L < 2 ^ 128) (hA : 0 < min a b) :
    getAmount0Delta a b L true = some (amount0Ceil L (min a b) (max a b)) := by
  have hB : 0 < max a b := Nat.lt_of_lt_of_le hA (by omega)
  have hAB : min a b ≤ max a b := by omega
  have hq := amount0_quot_lt (A := min a b) (B := max a b) hL
  have hc : ceilDiv (L * 2 ^ 96 * (max a b - min a b)) (max a b) < 2 ^ 256 := by
    rw [ceilDiv]; split <;> omega
  unfold getAmount0Delta
  simp only [Nat.ne_of_gt hA, ite_false, ite_true]
  rw [FullMath.mulDivRoundingUp_of_cond (Nat.ne_of_gt hB) hc]
  simp only [Option.map_some, amount0Ceil, UnsafeMath.divRoundingUp_eq_ceilDiv (Nat.ne_of_gt hA)]

/-- Floor below the exact amount: `amount0Floor · (B·A) ≤ L·2^96·(B−A)`. -/
theorem amount0Floor_mul_le (L A B : Nat) :
    amount0Floor L A B * (B * A) ≤ L * 2 ^ 96 * (B - A) := by
  rw [amount0Floor, Nat.mul_comm]; exact Nat.mul_div_le _ _

/-- Ceiling above the exact amount: `L·2^96·(B−A) ≤ amount0Ceil · (B·A)`. -/
theorem le_amount0Ceil_mul {L A B : Nat} (hA : A ≠ 0) (hB : B ≠ 0) :
    L * 2 ^ 96 * (B - A) ≤ amount0Ceil L A B * (B * A) := by
  have h1 := le_ceilDiv_mul hB (L * 2 ^ 96 * (B - A))
  have h2 := le_ceilDiv_mul hA (ceilDiv (L * 2 ^ 96 * (B - A)) B)
  rw [amount0Ceil]
  calc L * 2 ^ 96 * (B - A) ≤ ceilDiv (L * 2 ^ 96 * (B - A)) B * B := h1
    _ ≤ ceilDiv (ceilDiv (L * 2 ^ 96 * (B - A)) B) A * A * B := Nat.mul_le_mul_right B h2
    _ = _ := by rw [Nat.mul_assoc, Nat.mul_comm A B]

theorem amount0Floor_le_amount0Ceil {L A B : Nat} (hA : A ≠ 0) (hB : B ≠ 0) :
    amount0Floor L A B ≤ amount0Ceil L A B := by
  have h1 := amount0Floor_mul_le L A B
  have h2 := le_amount0Ceil_mul (L := L) hA hB
  have hpos : 0 < B * A := Nat.mul_pos (Nat.pos_of_ne_zero hB) (Nat.pos_of_ne_zero hA)
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) hpos

/-- Rounded down, `getAmount1Delta` is `amount1Floor`; it never reverts. -/
theorem getAmount1Delta_down_eq {a b L : Nat} (hL : L < 2 ^ 128) (ha : a < 2 ^ 160)
    (hb : b < 2 ^ 160) :
    getAmount1Delta a b L false = some (amount1Floor L (min a b) (max a b)) := by
  have hd : absDiff a b = max a b - min a b := by unfold absDiff; omega
  have hlt : L * absDiff a b < 2 ^ 128 * 2 ^ 160 :=
    Nat.mul_lt_mul_of_lt_of_le hL (by omega) (Nat.two_pow_pos _)
  have hq : L * absDiff a b / q96 < 2 ^ 256 := by unfold q96; omega
  unfold getAmount1Delta
  rw [FullMath.mulDiv_of_cond (by unfold q96; omega) hq]
  simp only [Option.map_some, Bool.false_eq_true, and_false, ite_false, amount1Floor, hd, q96]
  unfold addW
  rw [Nat.add_zero, Nat.mod_eq_of_lt (by rw [← hd]; unfold q96 at hq; exact hq)]

/-- Rounded up, `getAmount1Delta` is `amount1Ceil`; it never reverts. -/
theorem getAmount1Delta_up_eq {a b L : Nat} (hL : L < 2 ^ 128) (ha : a < 2 ^ 160)
    (hb : b < 2 ^ 160) :
    getAmount1Delta a b L true = some (amount1Ceil L (min a b) (max a b)) := by
  have hd : absDiff a b = max a b - min a b := by unfold absDiff; omega
  have hlt : L * absDiff a b < 2 ^ 128 * 2 ^ 160 :=
    Nat.mul_lt_mul_of_lt_of_le hL (by omega) (Nat.two_pow_pos _)
  have hq2 : L * absDiff a b / q96 < 2 ^ 192 := by unfold q96; omega
  have hq : L * absDiff a b / q96 < 2 ^ 256 := by omega
  unfold getAmount1Delta
  rw [FullMath.mulDiv_of_cond (by unfold q96; omega) hq]
  rw [hd] at hq2 ⊢
  simp only [Option.map_some, and_true, amount1Ceil, ceilDiv, Option.some.injEq]
  unfold addW
  unfold q96 at hq2 ⊢
  simp only [Nat.reducePow] at hq2 ⊢
  split <;> split <;> omega

/-- Floor below the exact amount: `amount1Floor · 2^96 ≤ L·(B−A)`. -/
theorem amount1Floor_mul_le (L A B : Nat) : amount1Floor L A B * 2 ^ 96 ≤ L * (B - A) := by
  rw [amount1Floor, Nat.mul_comm]; exact Nat.mul_div_le _ _

/-- Ceiling above the exact amount: `L·(B−A) ≤ amount1Ceil · 2^96`. -/
theorem le_amount1Ceil_mul (L A B : Nat) : L * (B - A) ≤ amount1Ceil L A B * 2 ^ 96 :=
  le_ceilDiv_mul (by norm_num only) _

theorem amount1Floor_le_amount1Ceil (L A B : Nat) : amount1Floor L A B ≤ amount1Ceil L A B :=
  Nat.div_le_ceilDiv _ _

end SqrtPriceMath

end Blanc.CL
