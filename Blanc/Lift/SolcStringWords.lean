import Blanc.Lift.SolcStringClear

/-! # Word arithmetic for the Solidity string writer -/

namespace Blanc.Lift.SolcStringStore

open Jaune

/-- A short header carries twice the length in the low byte. -/
theorem shortValue_low (data len : U256) (small : len.toNat < 32) :
    (shortValue data len).toNat % 256 = 2 * len.toNat := by
  have twice : (len + len).toNat = 2 * len.toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
    omega
  change (shortValue data len).toNat % 2 ^ 8 = _
  unfold shortValue
  rw [U256.toNat_or, U256.toNat_and, twice,
    ← Nat.and_two_pow_sub_one_eq_mod, Nat.and_or_distrib_right, Nat.and_assoc,
    show (Nat.toU256 (2 ^ 256 - 256)).toNat &&& (2 ^ 8 - 1) = 0 by decide,
    Nat.and_zero, Nat.zero_or, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem longValue_eq (len : U256) (fits : len.toNat < 2 ^ 255) :
    (1 + (len + len)).toNat = 2 * len.toNat + 1 := by
  have twice : (len + len).toNat = 2 * len.toNat := by
    rw [U256.toNat_add, Nat.lowBits_eq_of_lt (by omega)]
    omega
  rw [inc_eq (by omega), twice]

private theorem lowBit (old : U256) :
    U256.and 1 old = 0 ↔ old.toNat % 2 = 0 := by
  have h : (U256.and 1 old).toNat = old.toNat % 2 := by
    rw [U256.toNat_and, Nat.and_comm, show (1 : U256).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  rw [← h]
  exact ⟨fun e => by rw [e, U256.toNat_zero], fun e => by apply U256.toNat_inj; exact e⟩

/-- The loop uses the rounded-up old byte count even for a short header.
The mask selects just its low byte in that case. -/
theorem oldCount_eq (old : U256) :
    (oldCount old).toNat =
      ((if old.toNat % 2 = 0 then old.toNat % 256 else old.toNat) / 2 + 31) / 32 := by
  let decoded := U256.and (256 * (U256.and 1 old).eqCheck 0 - 1) old
  have mask : decoded.toNat = if old.toNat % 2 = 0 then old.toNat % 256 else old.toNat := by
    unfold decoded U256.eqCheck
    simp only [lowBit]
    split
    · rw [U256.toNat_and, Nat.and_comm, show ((256 : U256) * 1 - 1).toNat = 2 ^ 8 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod]
    · rw [U256.toNat_and, Nat.and_comm, show ((256 : U256) * 0 - 1).toNat = 2 ^ 256 - 1 by decide,
        Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (U256.toNat_lt old)]
  change ((31 + decoded / 2) / (32 : U256)).toNat = _
  have h := U256.toNat_lt decoded
  rw [U256.toNat_div (by decide), U256.toNat_add, U256.toNat_div (by decide),
    show (2 : U256).toNat = 2 from rfl, show (31 : U256).toNat = 31 from rfl,
    show (32 : U256).toNat = 32 from rfl, Nat.lowBits_eq_of_lt (by omega), mask, Nat.add_comm]

end Blanc.Lift.SolcStringStore
