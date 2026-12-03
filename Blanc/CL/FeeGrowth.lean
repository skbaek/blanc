import Blanc.CL.Principal

/-!
# Fee growth and a position's uncollected fees (v4-core `v4.0.0`)

The fee counters of `Pool.sol` and `Position.sol`, at the contract's widths: every counter is a
`uint256` and every operation on counters is unchecked, so it wraps modulo `2^256`.

* `getFeeGrowthInside`: the growth inside `[lo, hi)` from the global growth, the two ticks'
  `feeGrowthOutside`, and the **stored** tick (three cases, wrapping subtraction).
* `feesOwed`: `FullMath.mulDiv(inside − last, liquidity, 2^128)` with the subtraction wrapping
  (`Position.update`); it is the liquidity *before* the update that is multiplied.
* `crossTick`, `updateTick`'s initialisation of `feeGrowthOutside`, and `donate`'s credit.

And the same quantities **unwrapped and rational**, as the potential needs them (fixed
decision 3): `feeGrowthInsideU` over integer (ghost) counters, `feesExact` in `ℚ`. The bridge:
the contract's `feesOwed`, computed from counters congruent to the ghosts, is the floor of
`feesExact` and so at most it, whenever less than one word of growth separates the snapshot from
the growth inside (`feesOwed_eq_floor`, `feesOwed_le_exact`).
-/

namespace Blanc.CL

open Jaune

/-- The fee fields of a tick record (`Pool.TickInfo`), side by side. -/
structure TickInfo where
  liquidityGross : Nat
  liquidityNet : Int
  feeGrowthOutside0 : Nat
  feeGrowthOutside1 : Nat
deriving DecidableEq, Repr, Inhabited

/-- A side's `feeGrowthOutside` of a tick record. -/
def TickInfo.outside (t : TickInfo) (i : Fin 2) : Nat :=
  if i = 0 then t.feeGrowthOutside0 else t.feeGrowthOutside1

/-- `Pool.getFeeGrowthInside`, one side: wrapping subtractions at 256 bits. -/
def getFeeGrowthInside (tick lo hi : Int) (global outLo outHi : Nat) : Nat :=
  if tick < lo then subW outLo outHi
  else if hi ≤ tick then subW outHi outLo
  else subW (subW global outLo) outHi

/-- `Position.update`'s fee computation, one side:
`FullMath.mulDiv(inside − last, liquidity, 2^128)`, the subtraction unchecked. -/
def feesOwed (inside last L : Nat) : Nat := subW inside last * L / 2 ^ 128

/-- A position of liquidity `0` is owed no fees. -/
theorem feesOwed_zero_liquidity (inside last : Nat) : feesOwed inside last 0 = 0 := by
  unfold feesOwed
  rw [Nat.mul_zero, Nat.zero_div]

/-- The `FullMath.mulDiv` the contract calls is `feesOwed` on a `uint128` liquidity: it never
reverts there. -/
theorem mulDiv_feesOwed {inside last L : Nat} (hL : L < 2 ^ 128) :
    FullMath.mulDiv (subW inside last) L (2 ^ 128) = some (feesOwed inside last L) := by
  have h1 := subW_lt inside last
  have h2 : subW inside last * L < 2 ^ 256 * 2 ^ 128 :=
    Nat.mul_lt_mul_of_lt_of_le h1 (Nat.le_of_lt hL) (by omega)
  apply FullMath.mulDiv_of_cond (by norm_num only)
  exact Nat.div_lt_of_lt_mul (by omega)

/-- `Position.update(liquidityDelta, inside0, inside1)` on a position with liquidity `L` and
snapshots `last0, last1`: reverts on a zero-liquidity poke (`CannotUpdateEmptyPosition`) and on
`addDelta`'s over- or underflow; returns the new liquidity and the fees owed on both sides
(computed with the liquidity *before* the update). The new snapshots are `inside0, inside1`. -/
def positionUpdate (L : Nat) (d : Int) (inside0 inside1 last0 last1 : Nat) :
    Option (Nat × Nat × Nat) :=
  let fees := (feesOwed inside0 last0 L, feesOwed inside1 last1 L)
  if d = 0 then
    if L = 0 then none else some (L, fees)
  else
    (LiquidityMath.addDelta L d).map fun L' => (L', fees)

/-- `Pool.modifyLiquidity`'s `feeDelta`: the fees owed through `toInt128`, reverting at
`2^127` or more. -/
def feeDelta (fees0 fees1 : Nat) : Option (Int × Int) :=
  match toInt128U fees0, toInt128U fees1 with
  | some a, some b => some (a, b)
  | _, _ => none

/-- `Pool.crossTick`, one side: the tick's outside growth becomes `global − outside` (wrapping). -/
def crossOutside (global outside : Nat) : Nat := subW global outside

/-- `Pool.updateTick`'s initialisation, one side: a tick whose gross liquidity was zero takes the
global growth as its outside growth when it is at or below the stored tick, and keeps its
stored value (zero for a cleared tick) otherwise. -/
def initOutside (wasEmpty : Bool) (t tick : Int) (global outside : Nat) : Nat :=
  if wasEmpty ∧ t ≤ tick then global else outside

/-- The growth one unit of active liquidity earns from `amount`: `simpleMulDiv(amount, 2^128,
liquidity)`, the product unchecked. Used by `donate` and by a swap step's credit. -/
def growthCredit (amount L : Nat) : Nat := UnsafeMath.simpleMulDiv amount (2 ^ 128) L

/-- **The growth of a credit fits in a word**, so the conversion in `swapStep` and `donateCredit`
loses nothing: `growthCredit` is a division of a product reduced modulo `2^256`. -/
theorem growthCredit_lt (amount L : Nat) : growthCredit amount L < 2 ^ 256 := by
  unfold growthCredit UnsafeMath.simpleMulDiv evmDiv mulW
  split
  · exact Nat.two_pow_pos 256
  · exact lt_of_le_of_lt (Nat.div_le_self _ _) (Nat.mod_lt _ (Nat.two_pow_pos 256))

/-- `Pool.donate`, one side: reverts on zero active liquidity (`NoLiquidityToReceiveFees`) and
when either amount is `2^127` or more (`toInt128`); otherwise credits each positive amount's
`growthCredit` to the global growth, wrapping. Returns the new global growth on this side. -/
def donateGrowth (L amount0 amount1 : Nat) (i : Fin 2) (global : Nat) : Option Nat :=
  if L = 0 ∨ 2 ^ 127 ≤ amount0 ∨ 2 ^ 127 ≤ amount1 then none
  else
    let amount := if i = 0 then amount0 else amount1
    some (if 0 < amount then addW global (growthCredit amount L) else global)

/-- On a positive liquidity and an amount below `2^128`, the credit is the floor
`⌊amount · 2^128 / L⌋` (no wrap). -/
theorem growthCredit_eq {amount L : Nat} (hL : L ≠ 0) (ha : amount < 2 ^ 128) :
    growthCredit amount L = amount * 2 ^ 128 / L := by
  unfold growthCredit
  apply UnsafeMath.simpleMulDiv_eq hL
  have : amount * 2 ^ 128 < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul_of_pos_right ha (by norm_num only)
  omega

/-! ### Unwrapped and rational -/

/-- The growth inside a range over unwrapped (ghost) counters: the same three cases, no
reduction. -/
def feeGrowthInsideU (tick lo hi : Int) (global outLo outHi : Int) : Int :=
  if tick < lo then outLo - outHi
  else if hi ≤ tick then outHi - outLo
  else global - outLo - outHi

/-- **A position's exact uncollected fees**: `(inside − last) · L / 2^128` over unwrapped
counters, in `ℚ`. -/
def feesExact (inside last : Int) (L : Nat) : ℚ := ((inside - last : Int) : ℚ) * L / 2 ^ 128

/-- The wrapped growth inside is the unwrapped one reduced modulo `2^256`, when the stored
counters are the ghosts reduced. -/
theorem getFeeGrowthInside_wrap (tick lo hi : Int) {global outLo outHi : Nat}
    {globalU outLoU outHiU : Int}
    (hg : (global : Int) = globalU % 2 ^ 256) (hl : (outLo : Int) = outLoU % 2 ^ 256)
    (hh : (outHi : Int) = outHiU % 2 ^ 256) :
    getFeeGrowthInside tick lo hi global outLo outHi
      = wrapU 256 (feeGrowthInsideU tick lo hi globalU outLoU outHiU) := by
  have e : ∀ x y : Int, x % 2 ^ 256 = y % 2 ^ 256 → wrapU 256 x = wrapU 256 y := by
    intro x y h; unfold wrapU; rw [h]
  have key2 : ∀ x : Int, ((wrapU 256 x : Nat) : Int) = x % 2 ^ 256 := wrapU_emod 256
  unfold getFeeGrowthInside feeGrowthInsideU subW
  split
  · apply e; rw [hl, hh]; omega
  · split
    · apply e; rw [hl, hh]; omega
    · apply e; rw [key2, hg, hl, hh]; omega

/-- **The contract's fees are the floor of the exact fees**, when the stored growth and snapshot
are the ghosts reduced and less than one word of growth separates them. -/
theorem feesOwed_eq_floor {inside last : Nat} {insideU lastU : Int} (L : Nat)
    (hi : (inside : Int) = insideU % 2 ^ 256) (hl : (last : Int) = lastU % 2 ^ 256)
    (h0 : lastU ≤ insideU) (h1 : insideU - lastU < 2 ^ 256) :
    feesOwed inside last L = (insideU - lastU).toNat * L / 2 ^ 128 := by
  unfold feesOwed subW
  congr 2
  have : wrapU 256 ((inside : Int) - last) = wrapU 256 (insideU - lastU) := by
    unfold wrapU; rw [hi, hl]; congr 1; omega
  rw [this]
  unfold wrapU
  rw [Int.emod_eq_of_lt (by omega) h1]

/-- **The contract's fees are at most the exact fees** under the same conditions. -/
theorem feesOwed_le_exact {inside last : Nat} {insideU lastU : Int} (L : Nat)
    (hi : (inside : Int) = insideU % 2 ^ 256) (hl : (last : Int) = lastU % 2 ^ 256)
    (h0 : lastU ≤ insideU) (h1 : insideU - lastU < 2 ^ 256) :
    (feesOwed inside last L : ℚ) ≤ feesExact insideU lastU L := by
  rw [feesOwed_eq_floor L hi hl h0 h1]
  unfold feesExact
  rw [le_div_iff₀ (by norm_num only)]
  have h := Nat.div_mul_le_self ((insideU - lastU).toNat * L) (2 ^ 128)
  have hc : (((insideU - lastU).toNat : Nat) : ℚ) = ((insideU - lastU : Int) : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  calc (((insideU - lastU).toNat * L / 2 ^ 128 : Nat) : ℚ) * 2 ^ 128
      = (((insideU - lastU).toNat * L / 2 ^ 128 * 2 ^ 128 : Nat) : ℚ) := by push_cast; ring
    _ ≤ (((insideU - lastU).toNat * L : Nat) : ℚ) := by exact_mod_cast h
    _ = ((insideU - lastU : Int) : ℚ) * L := by push_cast; rw [hc]; push_cast; ring

/-! ### The wrapped, floored fees against the exact fees -/

/-- **Wrapped, floored fees are at most the exact fees**, whenever the unwrapped difference is
nonnegative (no upper bound: more than a word of growth makes the contract under-pay). -/
theorem feesOwed_le_feesExact {inside last : Nat} {insideU lastU : Int} (L : Nat)
    (hi : (inside : Int) = insideU % 2 ^ 256) (hl : (last : Int) = lastU % 2 ^ 256)
    (h0 : lastU ≤ insideU) :
    (feesOwed inside last L : ℚ) ≤ feesExact insideU lastU L := by
  have hw : subW inside last = (insideU - lastU).toNat % 2 ^ 256 := by
    unfold subW wrapU
    have : ((inside : Int) - last) % 2 ^ 256 = (insideU - lastU) % 2 ^ 256 := by
      rw [hi, hl]; omega
    rw [this]
    omega
  have hle : subW inside last ≤ (insideU - lastU).toNat := by rw [hw]; exact Nat.mod_le _ _
  unfold feesOwed feesExact
  rw [le_div_iff₀ (by positivity)]
  have hc : (((insideU - lastU).toNat : Nat) : ℚ) = ((insideU - lastU : Int) : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
  calc ((subW inside last * L / 2 ^ 128 : Nat) : ℚ) * 2 ^ 128
      = ((subW inside last * L / 2 ^ 128 * 2 ^ 128 : Nat) : ℚ) := by push_cast; ring
    _ ≤ ((subW inside last * L : Nat) : ℚ) := by exact_mod_cast Nat.div_mul_le_self _ _
    _ ≤ (((insideU - lastU).toNat * L : Nat) : ℚ) := by
        exact_mod_cast Nat.mul_le_mul_right L hle
    _ = ((insideU - lastU : Int) : ℚ) * L := by rw [Nat.cast_mul, hc]

end Blanc.CL
