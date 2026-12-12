import Blanc.Lift.WordBits

/-! # Updating the low address in a packed storage word -/

namespace Blanc.Lift.WordBits

open Jaune

/-- A masked update at byte offset zero keeps the entire upper 96 bits.
The optimized code uses the masks directly. -/
theorem U256.maskedAddress_high (old value : U256) :
    let mask := Nat.toU256 (2 ^ 160 - 1)
    (U256.or (U256.and mask value) (U256.and (~~~ mask) old)).toNat / 2 ^ 160 =
      old.toNat / 2 ^ 160 := by
  intro mask
  have high : (~~~ mask).toNat >>> 160 = 2 ^ 96 - 1 := by decide
  have low : mask.toNat >>> 160 = 0 := by decide
  rw [U256.toNat_or, U256.toNat_and, U256.toNat_and, ← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_or_distrib, Nat.shiftRight_and_distrib, Nat.shiftRight_and_distrib,
    low, Nat.zero_and, Nat.zero_or, high, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  have bound := U256.toNat_lt old
  omega

/-- The same update with explicit multiplication by the byte-offset factor. -/
theorem U256.packedAddress_high (old value : U256) :
    let mask := Nat.toU256 (2 ^ 160 - 1)
    (U256.or (U256.and mask value * 1) (U256.and (~~~ (mask * 1)) old)).toNat / 2 ^ 160 =
      old.toNat / 2 ^ 160 := by
  intro mask
  have unit (x : U256) : x * 1 = x := by
    apply U256.toNat_inj
    rw [U256.toNat_mul, show (1 : U256).toNat = 1 from rfl, Nat.mul_one,
      Nat.lowBits_eq_of_lt (U256.toNat_lt x)]
  rw [unit, unit]
  exact U256.maskedAddress_high old value

end Blanc.Lift.WordBits
