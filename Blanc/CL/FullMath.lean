import Jaune.MulDiv
import Blanc.CL.Width

/-!
# `FullMath` and `UnsafeMath` (v4-core `v4.0.0`): integer specification

`src/libraries/FullMath.sol` and `src/libraries/UnsafeMath.sol`. Arguments are the contract's
`uint256` values as naturals (below `2^256` wherever a theorem needs it); a revert is `none`.

* `FullMath.mulDiv a b d` computes `⌊a·b/d⌋` from the full 512-bit product. It reverts unless
  `d` exceeds the product's high word (`require(denominator > prod1)`), which is exactly "`d ≠ 0`
  and the quotient fits in 256 bits" (`mulDiv_isSome_iff`). The specification states the
  contract's own condition.
* `FullMath.mulDivRoundingUp` adds one when `mulmod(a, b, d) ≠ 0`, and reverts when that
  increment wraps (`require(++result > 0)`).
* `UnsafeMath.divRoundingUp x y` is `div(x, y) + gt(mod(x, y), 0)`: EVM division, so a zero
  divisor gives `0`, not a revert.
* `UnsafeMath.simpleMulDiv a b d` is `div(mul(a, b), d)`: the product **wraps** at 256 bits and a
  zero divisor gives `0`.

The rounding laws are Jaune's (`Jaune/MulDiv.lean`), applied, not restated.
-/

namespace Blanc.CL

open Jaune

namespace FullMath

/-- `FullMath.mulDiv`: `⌊a·b/d⌋`, reverting unless `d` exceeds the high word `⌊a·b/2^256⌋` of
the 512-bit product. -/
def mulDiv (a b d : Nat) : Option Nat :=
  if a * b / 2 ^ 256 < d then some (a * b / d) else none

/-- `FullMath.mulDivRoundingUp`: `mulDiv`, plus one when `a·b mod d ≠ 0`; the increment
reverts when it wraps to zero. -/
def mulDivRoundingUp (a b d : Nat) : Option Nat :=
  match mulDiv a b d with
  | none => none
  | some r => if a * b % d = 0 then some r else if r + 1 < 2 ^ 256 then some (r + 1) else none

/-- The contract's revert condition is "a nonzero divisor and a quotient that fits". -/
theorem mulDiv_cond_iff (a b d : Nat) : a * b / 2 ^ 256 < d ↔ d ≠ 0 ∧ a * b / d < 2 ^ 256 := by
  constructor
  · intro h
    have hd : d ≠ 0 := by omega
    refine ⟨hd, ?_⟩
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd)]
    have := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 256)).mp h
    rw [Nat.mul_comm (2 ^ 256) d]; exact this
  · rintro ⟨hd, h⟩
    rw [Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hd)] at h
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos 256), Nat.mul_comm d]; exact h

theorem mulDiv_isSome_iff (a b d : Nat) :
    (mulDiv a b d).isSome ↔ d ≠ 0 ∧ a * b / d < 2 ^ 256 := by
  rw [← mulDiv_cond_iff]; unfold mulDiv; split <;> simp_all only [Nat.reducePow, Option.isSome_some, not_lt, Option.isSome_none, Bool.false_eq_true, false_iff]

theorem mulDiv_eq_some {a b d r : Nat} (h : mulDiv a b d = some r) : r = a * b / d := by
  unfold mulDiv at h; split at h <;> simp_all only [Nat.reducePow, Option.some.injEq, not_lt, reduceCtorEq]

theorem mulDiv_of_cond {a b d : Nat} (hd : d ≠ 0) (h : a * b / d < 2 ^ 256) :
    mulDiv a b d = some (a * b / d) := by
  unfold mulDiv; rw [ite_eq_left ((mulDiv_cond_iff a b d).mpr ⟨hd, h⟩)]

theorem mulDiv_ne_zero {a b d r : Nat} (h : mulDiv a b d = some r) : d ≠ 0 := by
  unfold mulDiv at h; split at h
  · omega
  · simp only [reduceCtorEq] at h

/-- `mulDivRoundingUp` is Jaune's `ceilDiv` of the product, where it does not revert. -/
theorem mulDivRoundingUp_eq_some {a b d r : Nat} (h : mulDivRoundingUp a b d = some r) :
    r = ceilDiv (a * b) d := by
  unfold mulDivRoundingUp at h
  split at h
  · simp only [reduceCtorEq] at h
  · rename_i r0 h0
    have := mulDiv_eq_some h0
    rw [ceilDiv]
    split at h
    · simp_all only [Option.some.injEq, ↓reduceIte, add_zero]
    · split at h <;> simp_all only [Nat.reducePow, Option.some.injEq, ↓reduceIte, not_lt, Nat.reduceLeDiff, reduceCtorEq]

theorem mulDivRoundingUp_ne_zero {a b d r : Nat} (h : mulDivRoundingUp a b d = some r) :
    d ≠ 0 := by
  unfold mulDivRoundingUp at h
  split at h
  · simp only [reduceCtorEq] at h
  · exact mulDiv_ne_zero (by assumption)

/-- When it reverts: exactly when the ceiling does not fit, or the divisor is zero. -/
theorem mulDivRoundingUp_of_cond {a b d : Nat} (hd : d ≠ 0) (h : ceilDiv (a * b) d < 2 ^ 256) :
    mulDivRoundingUp a b d = some (ceilDiv (a * b) d) := by
  have hf : a * b / d < 2 ^ 256 := Nat.lt_of_le_of_lt (Nat.div_le_ceilDiv _ _) h
  unfold mulDivRoundingUp
  rw [mulDiv_of_cond hd hf]
  simp only
  unfold ceilDiv at h ⊢
  split <;> simp_all only [ne_eq, ↓reduceIte, add_zero, Nat.reducePow]

/-! ### Rounding direction (Jaune's laws) -/

/-- Floor: the result, scaled back, is at most the product, and one more overshoots. -/
theorem mulDiv_bounds {a b d r : Nat} (h : mulDiv a b d = some r) :
    d * r ≤ a * b ∧ a * b < d * (r + 1) := by
  rw [mulDiv_eq_some h]
  exact ⟨Nat.mul_div_mul_le a b d, Nat.lt_mul_div_add_one (mulDiv_ne_zero h) a b⟩

/-- Ceiling: the result, scaled back, covers the product by less than one quantum. -/
theorem mulDivRoundingUp_bounds {a b d r : Nat} (h : mulDivRoundingUp a b d = some r) :
    a * b ≤ r * d ∧ r * d < a * b + d := by
  have hd := mulDivRoundingUp_ne_zero h
  rw [mulDivRoundingUp_eq_some h]
  exact ⟨le_ceilDiv_mul hd _, ceilDiv_mul_lt hd _⟩

/-- Floor at most ceiling, on the same arguments. -/
theorem mulDiv_le_mulDivRoundingUp {a b d r s : Nat} (h : mulDiv a b d = some r)
    (h' : mulDivRoundingUp a b d = some s) : r ≤ s := by
  rw [mulDiv_eq_some h, mulDivRoundingUp_eq_some h']; exact Nat.div_le_ceilDiv _ _

end FullMath

namespace UnsafeMath

/-- `UnsafeMath.divRoundingUp`: `div(x, y) + gt(mod(x, y), 0)`, with EVM division (a zero
divisor gives `0`). -/
def divRoundingUp (x y : Nat) : Nat := evmDiv x y + if evmMod x y > 0 then 1 else 0

/-- `UnsafeMath.simpleMulDiv`: `div(mul(a, b), d)`; the product wraps at 256 bits and a zero
divisor gives `0`. -/
def simpleMulDiv (a b d : Nat) : Nat := evmDiv (mulW a b) d

/-- On a nonzero divisor `divRoundingUp` is Jaune's `ceilDiv`. -/
theorem divRoundingUp_eq_ceilDiv {x y : Nat} (hy : y ≠ 0) : divRoundingUp x y = ceilDiv x y := by
  unfold divRoundingUp evmDiv evmMod ceilDiv
  simp only [hy, ite_false]
  split <;> split <;> omega

theorem divRoundingUp_zero (x : Nat) : divRoundingUp x 0 = 0 := by
  simp only [divRoundingUp, evmDiv, ↓reduceIte, evmMod, gt_iff_lt, lt_self_iff_false, add_zero]

/-- Where the product does not wrap and the divisor is nonzero, `simpleMulDiv` is the floor. -/
theorem simpleMulDiv_eq {a b d : Nat} (hd : d ≠ 0) (h : a * b < 2 ^ 256) :
    simpleMulDiv a b d = a * b / d := by
  unfold simpleMulDiv evmDiv mulW
  rw [ite_eq_right hd, Nat.mod_eq_of_lt h]

end UnsafeMath

end Blanc.CL
