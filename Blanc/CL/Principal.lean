import Blanc.CL.SqrtPriceMath
import Blanc.CL.TickMathMono
import Mathlib.Algebra.Order.Field.Rat

/-!
# A position's principal: `Pool.modifyLiquidity`'s amounts (v4-core `v4.0.0`)

`Pool.modifyLiquidity` charges or credits, for a change `d` of a position's liquidity over the
range `[lo, hi)`, an amount on each side chosen by the pool's **stored tick** `tick` and valued
at its **stored price** `sqrtP`:

* `tick < lo`: only token 0, over `[P(lo), P(hi)]`;
* `lo ≤ tick < hi`: token 0 over `[sqrtP, P(hi)]` and token 1 over `[P(lo), sqrtP]`, and the
  pool's active liquidity changes by `d` (`LiquidityMath.addDelta`, reverting on over- or
  underflow);
* `hi ≤ tick`: only token 1, over `[P(lo), P(hi)]`.

A removal (`d < 0`) is credited, rounded down; an addition is charged, rounded up and negated;
each amount passes `toInt256` and then `toInt128`. `modifyLiquidityDelta` is that code, with
`checkTicks` and `getSqrtPriceAtTick`'s reverts. `principalDown`, `principalUp` and
`principalSigned` are the same amounts as plain formulas (no reverts), and
`modifyLiquidityDelta_eq` says the contract's amounts are those formulas whenever it returns.

`principalExact` is the unrounded amount, in `ℚ`, that the inductive potential of goal row C2
uses (fixed decision 3); `principalDown_le_exact` and `exact_le_principalUp` are the rounding
directions.
-/

namespace Blanc.CL

open Jaune SqrtPriceMath TickMath

namespace LiquidityMath

/-- `LiquidityMath.addDelta(uint128 x, int128 y)`: reverts unless `x + y` is a `uint128`. -/
def addDelta (x : Nat) (y : Int) : Option Nat :=
  if 0 ≤ (x : Int) + y ∧ (x : Int) + y < 2 ^ 128 then some ((x : Int) + y).toNat else none

theorem addDelta_eq {x : Nat} {y : Int} {z : Nat} (h : addDelta x y = some z) :
    (z : Int) = x + y ∧ z < 2 ^ 128 := by
  unfold addDelta at h
  split at h
  · rename_i hc; simp only [Option.some.injEq] at h; subst h; omega
  · simp only [reduceCtorEq] at h

end LiquidityMath

/-- `Pool.checkTicks`: reverts unless `lo < hi`, `MIN_TICK ≤ lo` and `hi ≤ MAX_TICK`. -/
def checkTicks (lo hi : Int) : Prop := lo < hi ∧ -887272 ≤ lo ∧ hi ≤ 887272

instance (lo hi : Int) : Decidable (checkTicks lo hi) := by unfold checkTicks; infer_instance

/-- `Option` sequencing for the amounts below. -/
private def both (x y : Option Int) : Option (Int × Int) :=
  match x, y with
  | some a, some b => some (a, b)
  | _, _ => none

/-- The amounts `(delta0, delta1)` of `Pool.modifyLiquidity` for a liquidity change `d` over
`[lo, hi)` at stored tick `tick` and stored price `sqrtP`, from the owner's side: positive is
credited to the owner, negative charged. (The active-liquidity update of the in-range case is
`modifyLiquidityActive`.) -/
def modifyLiquidityDelta (tick lo hi : Int) (sqrtP : Nat) (d : Int) : Option (Int × Int) :=
  if ¬ checkTicks lo hi then none
  else if d = 0 then some (0, 0)
  else
    match getSqrtPriceAtTick lo, getSqrtPriceAtTick hi with
    | some pl, some ph =>
      if tick < lo then
        both ((getAmount0DeltaSigned pl ph d).bind toInt128) (some 0)
      else if tick < hi then
        both ((getAmount0DeltaSigned sqrtP ph d).bind toInt128)
          ((getAmount1DeltaSigned pl sqrtP d).bind toInt128)
      else
        both (some 0) ((getAmount1DeltaSigned pl ph d).bind toInt128)
    | _, _ => none

/-- The pool's active liquidity after `Pool.modifyLiquidity`: changed by `d` only when the stored
tick is in `[lo, hi)`, through `addDelta`. -/
def modifyLiquidityActive (tick lo hi : Int) (active : Nat) (d : Int) : Option Nat :=
  if d ≠ 0 ∧ lo ≤ tick ∧ tick < hi then LiquidityMath.addDelta active d else some active

/-- The token-0 amount over two prices, rounded down, prices in either order. -/
def amount0Down (L a b : Nat) : Nat := amount0Floor L (min a b) (max a b)
/-- The token-0 amount over two prices, rounded up. -/
def amount0Up (L a b : Nat) : Nat := amount0Ceil L (min a b) (max a b)
/-- The token-1 amount over two prices, rounded down. -/
def amount1Down (L a b : Nat) : Nat := amount1Floor L (min a b) (max a b)
/-- The token-1 amount over two prices, rounded up. -/
def amount1Up (L a b : Nat) : Nat := amount1Ceil L (min a b) (max a b)

/-- **The principal a position of liquidity `L` over `[lo, hi)` is credited on side `i`, rounded
down**, at stored price `sqrtP` and stored tick `tick`: what removing all of `L` credits, where
the removal returns. This is the principal of `V4.claim`. A full removal returns only if, on each
side, the principal, the uncollected fees (`feesOwed`) and their sum are each below `2^127`: the
first two are cast by `toInt128` in `Pool.modifyLiquidity` (`modifyLiquidityDelta`, `feeDelta`),
the sum by `PoolManager.modifyLiquidity`'s `BalanceDelta` addition, which is not transcribed here. -/
def principalDown (i : Fin 2) (L : Nat) (lo hi : Int) (sqrtP : Nat) (tick : Int) : Nat :=
  let pl := sqrtPriceAtTick lo
  let ph := sqrtPriceAtTick hi
  if i = 0 then
    if tick < lo then amount0Down L pl ph else if tick < hi then amount0Down L sqrtP ph else 0
  else
    if tick < lo then 0 else if tick < hi then amount1Down L pl sqrtP else amount1Down L pl ph

/-- The same principal rounded up: what adding `L` charges. -/
def principalUp (i : Fin 2) (L : Nat) (lo hi : Int) (sqrtP : Nat) (tick : Int) : Nat :=
  let pl := sqrtPriceAtTick lo
  let ph := sqrtPriceAtTick hi
  if i = 0 then
    if tick < lo then amount0Up L pl ph else if tick < hi then amount0Up L sqrtP ph else 0
  else
    if tick < lo then 0 else if tick < hi then amount1Up L pl sqrtP else amount1Up L pl ph

/-- **The formula amount on side `i` for changing liquidity by `d`**, signed from the owner's
side: a removal is credited (positive, rounded down), an addition is charged (negative, rounded
up). -/
def principalSigned (i : Fin 2) (d : Int) (lo hi : Int) (sqrtP : Nat) (tick : Int) : Int :=
  if d < 0 then (principalDown i d.natAbs lo hi sqrtP tick : Int)
  else -(principalUp i d.natAbs lo hi sqrtP tick : Int)

/-- A position of liquidity `0` is credited no principal. -/
theorem principalDown_zero_liquidity (i : Fin 2) (lo hi : Int) (sqrtP : Nat) (t : Int) :
    principalDown i 0 lo hi sqrtP t = 0 := by
  unfold principalDown amount0Down amount1Down SqrtPriceMath.amount0Floor
    SqrtPriceMath.amount1Floor
  dsimp only
  split_ifs <;> simp only [Nat.zero_mul, Nat.zero_div]

/-! ### The contract's amounts are the formulas -/

private theorem both_some {x y : Option Int} {a b : Int} (h : both x y = some (a, b)) :
    x = some a ∧ y = some b := by
  unfold both at h; split at h <;> simp_all only [Option.some.injEq, Prod.mk.injEq, and_self, imp_false, reduceCtorEq]

private theorem bind_toInt128_some {x : Option Int} {a : Int} (h : x.bind toInt128 = some a) :
    x = some a := by
  cases x with
  | none => simp only [Option.bind_none, reduceCtorEq] at h
  | some v => simp only [Option.bind_some, toInt128] at h; split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]

private theorem bind_toInt256_some {x : Option Nat} {a : Int} (h : x.bind toInt256 = some a) :
    ∃ n, x = some n ∧ a = n := by
  cases x with
  | none => simp only [Option.bind_none, reduceCtorEq] at h
  | some v =>
    simp only [Option.bind_some, toInt256] at h
    split at h
    · exact ⟨v, rfl, by simp_all only [Nat.reducePow, Option.some.injEq]⟩
    · simp only [reduceCtorEq] at h

theorem getAmount0DeltaSigned_eq {a b : Nat} {d r : Int} (hA : 0 < min a b)
    (hd : d.natAbs < 2 ^ 128) (h : getAmount0DeltaSigned a b d = some r) :
    r = if d < 0 then (amount0Down d.natAbs a b : Int) else -(amount0Up d.natAbs a b : Int) := by
  unfold getAmount0DeltaSigned at h
  split at h
  · rename_i hneg
    obtain ⟨n, hn, rfl⟩ := bind_toInt256_some h
    rw [getAmount0Delta_down_eq hd hA] at hn
    simp only [Option.some.injEq] at hn
    rw [if_pos hneg, ← hn]; rfl
  · rename_i hneg
    cases hx : (getAmount0Delta a b d.natAbs true).bind toInt256 with
    | none => rw [hx] at h; simp only [Option.map_none, reduceCtorEq] at h
    | some v =>
      rw [hx] at h
      obtain ⟨n, hn, rfl⟩ := bind_toInt256_some hx
      rw [getAmount0Delta_up_eq hd hA] at hn
      simp only [Option.some.injEq, Option.map_some] at hn h
      rw [if_neg hneg, ← h, ← hn]; rfl

theorem getAmount1DeltaSigned_eq {a b : Nat} {d r : Int} (ha : a < 2 ^ 160) (hb : b < 2 ^ 160)
    (hd : d.natAbs < 2 ^ 128) (h : getAmount1DeltaSigned a b d = some r) :
    r = if d < 0 then (amount1Down d.natAbs a b : Int) else -(amount1Up d.natAbs a b : Int) := by
  unfold getAmount1DeltaSigned at h
  split at h
  · rename_i hneg
    obtain ⟨n, hn, rfl⟩ := bind_toInt256_some h
    rw [getAmount1Delta_down_eq hd ha hb] at hn
    simp only [Option.some.injEq] at hn
    rw [if_pos hneg, ← hn]; rfl
  · rename_i hneg
    cases hx : (getAmount1Delta a b d.natAbs true).bind toInt256 with
    | none => rw [hx] at h; simp only [Option.map_none, reduceCtorEq] at h
    | some v =>
      rw [hx] at h
      obtain ⟨n, hn, rfl⟩ := bind_toInt256_some hx
      rw [getAmount1Delta_up_eq hd ha hb] at hn
      simp only [Option.some.injEq, Option.map_some] at hn h
      rw [if_neg hneg, ← h, ← hn]; rfl

/-- **Where `Pool.modifyLiquidity` returns its amounts, they are `principalSigned`** on each side
(`d` an `int128`, the stored price a positive `uint160`). -/
theorem modifyLiquidityDelta_eq {tick lo hi : Int} {sqrtP : Nat} {d : Int} {δ0 δ1 : Int}
    (hp0 : 0 < sqrtP) (hp1 : sqrtP < 2 ^ 160) (hd : d.natAbs < 2 ^ 128)
    (h : modifyLiquidityDelta tick lo hi sqrtP d = some (δ0, δ1)) :
    δ0 = principalSigned 0 d lo hi sqrtP tick ∧ δ1 = principalSigned 1 d lo hi sqrtP tick := by
  unfold modifyLiquidityDelta at h
  split at h
  · simp only [reduceCtorEq] at h
  rename_i hck
  have hck' : checkTicks lo hi := by simpa only [Decidable.not_not] using hck
  obtain ⟨hlh, hlo, hhi⟩ := hck'
  rw [getSqrtPriceAtTick_some hlo (by omega), getSqrtPriceAtTick_some (by omega) hhi] at h
  have hpl := sqrtPriceAtTick_pos lo
  have hph := sqrtPriceAtTick_pos hi
  have hpl' := sqrtPriceAtTick_lt_two_pow_160 hlo (by omega)
  have hph' := sqrtPriceAtTick_lt_two_pow_160 (t := hi) (by omega) hhi
  split at h
  · rename_i hd0
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    subst hd0
    simp only [principalSigned, lt_self_iff_false, ↓reduceIte, principalUp, Fin.isValue, amount0Up,
      amount0Ceil, ceilDiv, Int.natAbs_zero, Nat.reducePow, zero_mul, Nat.zero_div, Nat.zero_mod,
      add_zero, ite_self, Nat.cast_zero, neg_zero, one_ne_zero, amount1Up, amount1Ceil, and_self]
  simp only at h
  unfold principalSigned principalDown principalUp
  simp only [Fin.isValue, ite_true, show ((1 : Fin 2) = 0) = False by decide, ite_false]
  split at h
  · rename_i htl
    obtain ⟨h0, h1⟩ := both_some h
    have := getAmount0DeltaSigned_eq (by omega) hd (bind_toInt128_some h0)
    simp only [Option.some.injEq] at h1
    rw [if_pos htl, if_pos htl, this, ← h1]
    constructor
    · split <;> rfl
    · split <;> simp only [Nat.cast_zero, neg_zero]
  split at h
  · rename_i htl htu
    obtain ⟨h0, h1⟩ := both_some h
    have e0 := getAmount0DeltaSigned_eq (by omega) hd (bind_toInt128_some h0)
    have e1 := getAmount1DeltaSigned_eq hpl' hp1 hd (bind_toInt128_some h1)
    rw [if_neg htl, if_pos htu, if_neg htl, if_pos htu, e0, e1]
    constructor <;> split <;> rfl
  · rename_i htl htu
    obtain ⟨h0, h1⟩ := both_some h
    have := getAmount1DeltaSigned_eq hpl' hph' hd (bind_toInt128_some h1)
    simp only [Option.some.injEq] at h0
    rw [if_neg htl, if_neg htu, if_neg htl, if_neg htu, this, ← h0]
    constructor
    · split <;> simp only [Nat.cast_zero, neg_zero]
    · split <;> rfl

/-! ### The exact principal and the rounding directions -/

/-- The unrounded token-0 amount over two prices: `L·2^96·(B−A) / (A·B)`. -/
def amount0Exact (L a b : Nat) : ℚ :=
  (L * 2 ^ 96 * (max a b - min a b) : Nat) / ((max a b * min a b : Nat) : ℚ)

/-- The unrounded token-1 amount over two prices: `L·(B−A) / 2^96`. -/
def amount1Exact (L a b : Nat) : ℚ := (L * (max a b - min a b) : Nat) / (2 ^ 96 : ℚ)

/-- **The exact principal** on side `i`, with the same case split on the stored tick: the
position term of the potential. -/
def principalExact (i : Fin 2) (L : Nat) (lo hi : Int) (sqrtP : Nat) (tick : Int) : ℚ :=
  let pl := sqrtPriceAtTick lo
  let ph := sqrtPriceAtTick hi
  if i = 0 then
    if tick < lo then amount0Exact L pl ph else if tick < hi then amount0Exact L sqrtP ph else 0
  else
    if tick < lo then 0 else if tick < hi then amount1Exact L pl sqrtP else amount1Exact L pl ph

theorem amount0Down_le_exact {L a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    (amount0Down L a b : ℚ) ≤ amount0Exact L a b := by
  unfold amount0Down amount0Exact
  have hpos : (0 : ℚ) < ((max a b * min a b : Nat) : ℚ) := by
    have : 0 < max a b * min a b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  rw [le_div_iff₀ hpos]
  exact_mod_cast amount0Floor_mul_le L (min a b) (max a b)

theorem exact_le_amount0Up {L a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    amount0Exact L a b ≤ (amount0Up L a b : ℚ) := by
  unfold amount0Up amount0Exact
  have hpos : (0 : ℚ) < ((max a b * min a b : Nat) : ℚ) := by
    have : 0 < max a b * min a b := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  rw [div_le_iff₀ hpos]
  exact_mod_cast le_amount0Ceil_mul (L := L) (A := min a b) (B := max a b) (by omega) (by omega)

theorem amount1Down_le_exact (L a b : Nat) : (amount1Down L a b : ℚ) ≤ amount1Exact L a b := by
  unfold amount1Down amount1Exact
  rw [le_div_iff₀ (by norm_num only)]
  exact_mod_cast amount1Floor_mul_le L (min a b) (max a b)

theorem exact_le_amount1Up (L a b : Nat) : amount1Exact L a b ≤ (amount1Up L a b : ℚ) := by
  unfold amount1Up amount1Exact
  rw [div_le_iff₀ (by norm_num only)]
  exact_mod_cast le_amount1Ceil_mul L (min a b) (max a b)

/-- **Rounded down, the principal is at most the exact principal** (a positive stored price). -/
theorem principalDown_le_exact (i : Fin 2) (L : Nat) (lo hi : Int) {sqrtP : Nat} (tick : Int)
    (hp : 0 < sqrtP) :
    (principalDown i L lo hi sqrtP tick : ℚ) ≤ principalExact i L lo hi sqrtP tick := by
  have hl := sqrtPriceAtTick_pos lo
  have hh := sqrtPriceAtTick_pos hi
  unfold principalDown principalExact
  simp only
  split
  · split
    · exact amount0Down_le_exact hl hh
    · split
      · exact amount0Down_le_exact hp hh
      · simp only [Nat.cast_zero, Std.le_refl]
  · split
    · simp only [Nat.cast_zero, Std.le_refl]
    · split
      · exact amount1Down_le_exact _ _ _
      · exact amount1Down_le_exact _ _ _

/-- **Rounded up, the principal is at least the exact principal.** -/
theorem exact_le_principalUp (i : Fin 2) (L : Nat) (lo hi : Int) {sqrtP : Nat} (tick : Int)
    (hp : 0 < sqrtP) :
    principalExact i L lo hi sqrtP tick ≤ (principalUp i L lo hi sqrtP tick : ℚ) := by
  have hl := sqrtPriceAtTick_pos lo
  have hh := sqrtPriceAtTick_pos hi
  unfold principalUp principalExact
  simp only
  split
  · split
    · exact exact_le_amount0Up hl hh
    · split
      · exact exact_le_amount0Up hp hh
      · simp only [Nat.cast_zero, Std.le_refl]
  · split
    · simp only [Nat.cast_zero, Std.le_refl]
    · split
      · exact exact_le_amount1Up _ _ _
      · exact exact_le_amount1Up _ _ _

/-! ### Facts about principal used by the model -/

theorem ceilDiv_zero_left (n : Nat) : Jaune.ceilDiv 0 n = 0 := by
  unfold Jaune.ceilDiv
  rw [Nat.zero_div, Nat.zero_mod, if_pos rfl]

/-- A zero change is charged and credited nothing. -/
theorem principalSigned_zero (i : Fin 2) (lo hi : Int) (p : Nat) (t : Int) :
    principalSigned i 0 lo hi p t = 0 := by
  unfold principalSigned principalUp amount0Up amount1Up amount0Ceil amount1Ceil
  simp only [Int.lt_irrefl, ite_false, Int.natAbs_zero, Nat.zero_mul, ceilDiv_zero_left]
  split_ifs <;> rfl

theorem amount0Exact_self (L a : Nat) : amount0Exact L a a = 0 := by
  unfold amount0Exact
  rw [Nat.max_self, Nat.min_self, Nat.sub_self, Nat.mul_zero, Nat.cast_zero, zero_div]

theorem amount1Exact_self (L a : Nat) : amount1Exact L a a = 0 := by
  unfold amount1Exact
  rw [Nat.max_self, Nat.min_self, Nat.sub_self, Nat.mul_zero, Nat.cast_zero, zero_div]

/-- **A position's exact principal on side `i` at price `sqrtP`**, in `ℚ`: the price clamped to
the range, then the unrounded amount formula. A function of the price alone. -/
def principalAt (i : Fin 2) (L : Nat) (lo hi : Int) (sqrtP : Nat) : ℚ :=
  let pl := sqrtPriceAtTick lo
  let ph := sqrtPriceAtTick hi
  let c := min (max sqrtP pl) ph
  if i = 0 then amount0Exact L c ph else amount1Exact L pl c

/-- **The contract's principal case split is the price clamp**, when the stored tick and price
agree (the upper end included) and the range is valid. -/
theorem principalExact_eq_principalAt (i : Fin 2) (L : Nat) {lo hi tick : Int} {sqrtP : Nat}
    (hck : checkTicks lo hi) (ht1 : -887272 ≤ tick) (ht2 : tick < 887272)
    (hp1 : sqrtPriceAtTick tick ≤ sqrtP) (hp2 : sqrtP ≤ sqrtPriceAtTick (tick + 1)) :
    principalExact i L lo hi sqrtP tick = principalAt i L lo hi sqrtP := by
  obtain ⟨hlh, hlo, hhi⟩ := hck
  have hlh' := sqrtPriceAtTick_le hlo (Int.le_of_lt hlh) hhi
  unfold principalExact principalAt
  dsimp only
  by_cases h1 : tick < lo
  · have : sqrtP ≤ sqrtPriceAtTick lo :=
      hp2.trans (sqrtPriceAtTick_le (by omega) (by omega) (by omega))
    have hc : min (max sqrtP (sqrtPriceAtTick lo)) (sqrtPriceAtTick hi) = sqrtPriceAtTick lo := by
      rw [Nat.max_eq_right this, Nat.min_eq_left hlh']
    rw [hc]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_pos hi0, if_pos h1]
    · rw [if_neg hi0, if_neg hi0, if_pos h1, amount1Exact_self]
  by_cases h2 : tick < hi
  · have a1 : sqrtPriceAtTick lo ≤ sqrtP :=
      (sqrtPriceAtTick_le hlo (by omega) (by omega)).trans hp1
    have a2 : sqrtP ≤ sqrtPriceAtTick hi :=
      hp2.trans (sqrtPriceAtTick_le (by omega) (by omega) hhi)
    have hc : min (max sqrtP (sqrtPriceAtTick lo)) (sqrtPriceAtTick hi) = sqrtP := by
      rw [Nat.max_eq_left a1, Nat.min_eq_left a2]
    rw [hc]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_pos hi0, if_neg h1, if_pos h2]
    · rw [if_neg hi0, if_neg hi0, if_neg h1, if_pos h2]
  · have a1 : sqrtPriceAtTick hi ≤ sqrtP :=
      (sqrtPriceAtTick_le (by omega) (by omega) (by omega)).trans hp1
    have hc : min (max sqrtP (sqrtPriceAtTick lo)) (sqrtPriceAtTick hi) = sqrtPriceAtTick hi := by
      rw [Nat.min_eq_right (a1.trans (Nat.le_max_left _ _))]
    rw [hc]
    by_cases hi0 : i = 0
    · rw [if_pos hi0, if_pos hi0, if_neg h1, if_neg h2, amount0Exact_self]
    · rw [if_neg hi0, if_neg hi0, if_neg h1, if_neg h2]

end Blanc.CL
