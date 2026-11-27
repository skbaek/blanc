import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Machine widths for the Uniswap v4 arithmetic specification

The contract's integer arithmetic at its own widths, over `Nat` (unsigned) and `Int` (signed)
values. Each helper is one Solidity or EVM operation, named for it:

* the unchecked (wrapping) operations of an `unchecked` block or of inline assembly:
  `wrapU n x` is `x` reduced into `[0, 2^n)`, `wrapI n x` is `x` reduced into
  `[-2^(n-1), 2^(n-1))`;
* the `SafeCast` conversions, which revert (`none`) instead of truncating;
* Solidity's checked arithmetic, which reverts on overflow.

A revert is `none` throughout the `Blanc.CL` specification.
-/

namespace Blanc.CL

/-- An unsigned value reduced modulo `2^n`: the result of an unchecked `uintN` operation. -/
def wrapU (n : Nat) (x : Int) : Nat := (x % (2 ^ n : Int)).toNat

/-- A signed value reduced into `[-2^(n-1), 2^(n-1))`: the result of an unchecked `intN`
operation (two's complement). -/
def wrapI (n : Nat) (x : Int) : Int :=
  if x % (2 ^ n : Int) < 2 ^ (n - 1) then x % (2 ^ n : Int) else x % (2 ^ n : Int) - 2 ^ n

/-- `x` is a value of `intN`. -/
def InI (n : Nat) (x : Int) : Prop := -2 ^ (n - 1) ≤ x ∧ x < 2 ^ (n - 1)

instance (n : Nat) (x : Int) : Decidable (InI n x) := by unfold InI; infer_instance

/-- Unchecked `uint256` addition (`add`). -/
def addW (a b : Nat) : Nat := (a + b) % 2 ^ 256

/-- Unchecked `uint256` subtraction (`sub`). -/
def subW (a b : Nat) : Nat := wrapU 256 ((a : Int) - b)

/-- Unchecked `uint256` multiplication (`mul`). -/
def mulW (a b : Nat) : Nat := a * b % 2 ^ 256

/-- `SafeCast.toUint160(uint256)`. -/
def toUint160 (x : Nat) : Option Nat := if x < 2 ^ 160 then some x else none

/-- `SafeCast.toInt256(uint256)`. -/
def toInt256 (x : Nat) : Option Int := if x < 2 ^ 255 then some (x : Int) else none

/-- `SafeCast.toInt128(uint256)`. -/
def toInt128U (x : Nat) : Option Int := if x < 2 ^ 127 then some (x : Int) else none

/-- `SafeCast.toInt128(int256)`. -/
def toInt128 (x : Int) : Option Int := if InI 128 x then some x else none

/-- Checked `intN` result: reverts when the exact value leaves the type. -/
def checkedI (n : Nat) (x : Int) : Option Int := if InI n x then some x else none

/-- Checked `uint256` addition. -/
def checkedAddW (a b : Nat) : Option Nat := if a + b < 2 ^ 256 then some (a + b) else none

/-- EVM `div`: a zero divisor gives zero. -/
def evmDiv (a b : Nat) : Nat := if b = 0 then 0 else a / b

/-- EVM `mod`: a zero divisor gives zero. -/
def evmMod (a b : Nat) : Nat := if b = 0 then 0 else a % b

/-- EVM `sdiv` on signed values: rounds toward zero; a zero divisor gives zero. (The EVM's one
overflow, `sdiv(-2^255, -1) = -2^255`, is not modelled: callers pass narrower values.) -/
def evmSDiv (a b : Int) : Int := if b = 0 then 0 else Int.tdiv a b

/-- EVM `smod` on signed values: the remainder takes the dividend's sign; a zero divisor gives
zero (where Lean's `Int.tmod a 0 = a`). -/
def evmSMod (a b : Int) : Int := if b = 0 then 0 else Int.tmod a b

/-- Solidity's checked `/` on unsigned values: a zero divisor reverts (panic `0x12`), even inside
an `unchecked` block. -/
def solDiv (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)

theorem wrapU_of_lt {n : Nat} {x : Nat} (h : x < 2 ^ n) : wrapU n x = x := by
  unfold wrapU
  have h' : (x : Int) < (2 ^ n : Int) := by exact_mod_cast h
  rw [Int.emod_eq_of_lt (by omega) h']
  simp only [Int.toNat_natCast]

theorem wrapU_lt (n : Nat) (x : Int) : wrapU n x < 2 ^ n := by
  unfold wrapU
  have hp : (0 : Int) < 2 ^ n := pow_pos (by norm_num only) n
  have h1 := Int.emod_nonneg x (ne_of_gt hp)
  have h2 := Int.emod_lt_of_pos x hp
  have : ((x % (2 ^ n : Int)).toNat : Int) < 2 ^ n := by rw [Int.toNat_of_nonneg h1]; exact h2
  exact_mod_cast this

/-- The wrapped value is congruent to the exact one. -/
theorem wrapU_emod (n : Nat) (x : Int) : (wrapU n x : Int) = x % (2 ^ n : Int) := by
  unfold wrapU
  have hp : (0 : Int) < 2 ^ n := pow_pos (by norm_num only) n
  exact Int.toNat_of_nonneg (Int.emod_nonneg x (ne_of_gt hp))

theorem subW_of_le {a b : Nat} (hb : b ≤ a) (ha : a < 2 ^ 256) : subW a b = a - b := by
  unfold subW
  have : ((a : Int) - b) = ((a - b : Nat) : Int) := by omega
  rw [this, wrapU_of_lt (by omega)]

theorem subW_lt (a b : Nat) : subW a b < 2 ^ 256 := wrapU_lt 256 _

theorem wrapI_of_inI {n : Nat} (hn : 0 < n) {x : Int} (h : InI n x) : wrapI n x = x := by
  unfold wrapI
  unfold InI at h
  have hpow : (2 : Int) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [hpow]
  have hq : (0 : Int) < 2 ^ (n - 1) := pow_pos (by norm_num only) _
  rcases le_or_gt 0 x with hx | hx
  · rw [Int.emod_eq_of_lt hx (by omega)]; simp only [h.2, ↓reduceIte]
  · have : x % (2 * 2 ^ (n - 1)) = x + 2 * 2 ^ (n - 1) := by
      rw [Int.emod_eq_iff (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      exact ⟨1, by ring⟩
    rw [this]
    simp only [show ¬ (x + 2 * 2 ^ (n - 1) < 2 ^ (n - 1)) by omega, ite_false]
    ring

/-! ### Facts about the width helpers, used by the model and the statements -/

theorem wrapI24_of_bounds {x : Int} (h1 : -8388608 ≤ x) (h2 : x < 8388608) : wrapI 24 x = x :=
  wrapI_of_inI (by norm_num only) (by unfold InI; norm_num only; omega)

theorem toInt256_some {x : Nat} {y : Int} (h : toInt256 x = some y) : y = x ∧ x < 2 ^ 255 := by
  unfold toInt256 at h
  split at h
  · rename_i hx; exact ⟨(Option.some.inj h).symm, hx⟩
  · cases h

theorem checkedAddW_some {a b c : Nat} (h : checkedAddW a b = some c) : c = a + b := by
  unfold checkedAddW at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem checkedI_some {n : Nat} {x y : Int} (h : checkedI n x = some y) : y = x := by
  unfold checkedI at h
  split at h
  · exact (Option.some.inj h).symm
  · cases h

theorem toInt128_some {x y : Int} (h : toInt128 x = some y) : y = x ∧ InI 128 x := by
  unfold toInt128 at h
  split at h
  · rename_i hx; exact ⟨(Option.some.inj h).symm, hx⟩
  · cases h

theorem wrapI256_of {x : Int} (h1 : -2 ^ 255 ≤ x) (h2 : x < 2 ^ 255) : wrapI 256 x = x :=
  wrapI_of_inI (by norm_num only) (by unfold InI; norm_num only; omega)

theorem addW_le (a b : Nat) : addW a b ≤ a + b := Nat.mod_le _ _

theorem flip_iff {fl : Bool} {a b : Nat} (h : fl = (decide (a = 0) != decide (b = 0))) :
    fl = true ↔ ¬ (a = 0 ↔ b = 0) := by
  subst h
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
    simp only [ha, hb, decide_true, decide_false, bne_self_eq_false, Bool.false_eq_true,
      Bool.bne_true, Bool.bne_false, Bool.not_false, Bool.not_true, iff_self, not_true_eq_false,
      iff_false, true_iff, not_false_eq_true, false_iff, Bool.true_bne, Bool.false_bne]

/-- `wrapI n` lands in `intN`. -/
theorem wrapI_inI {n : Nat} (hn : 0 < n) (x : Int) : Blanc.CL.InI n (Blanc.CL.wrapI n x) := by
  unfold Blanc.CL.wrapI Blanc.CL.InI
  have hpow : (2 : Int) ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [pow_succ]; ring
  rw [hpow]
  have hq : (0 : Int) < 2 ^ (n - 1) := pow_pos (by norm_num only) _
  have h0 : 0 ≤ x % (2 * 2 ^ (n - 1)) := Int.emod_nonneg _ (by omega)
  have h1 : x % (2 * 2 ^ (n - 1)) < 2 * 2 ^ (n - 1) := Int.emod_lt_of_pos _ (by omega)
  split <;> omega

end Blanc.CL
