import Jaune.WordBits

/-! # The address cast as a mask on EVM words -/

namespace Blanc.Lift

open Jaune

private abbrev mask160 : U256 := Nat.toU256 (2 ^ 160 - 1)

private theorem mask160_parts :
    mask160.1.1 = 0 ∧ mask160.1.2 = 0xffffffff ∧
      mask160.2.1 = 0xffffffffffffffff ∧ mask160.2.2 = 0xffffffffffffffff :=
  ⟨by decide, by decide, by decide, by decide⟩

theorem mask160_eq_toAddress_toU256 (x : U256) :
    (x &&& Nat.toU256 (2 ^ 160 - 1)) = x.toAddress.toU256 := by
  change (x &&& mask160) = x.toAddress.toU256
  rcases x with ⟨⟨hi1, hi0⟩, ⟨lo1, lo0⟩⟩
  rcases mask160_parts with ⟨hm1, hm2, hm3, hm4⟩
  have h1 : hi1 &&& mask160.1.1 = 0 := by
    rw [hm1, ← UInt64.toNat_inj]
    simp only [UInt64.toNat_and, UInt64.toNat_zero, Nat.and_zero]
  have h2 : hi0 &&& mask160.1.2 = hi0.toUInt32.toUInt64 := by
    rw [hm2, ← UInt64.toNat_inj, toUInt64_toUInt32, UInt64.toNat_and, UInt64.toNat_mod,
      show (0xffffffff : UInt64).toNat = 2 ^ 32 - 1 from rfl,
      show (4294967296 : UInt64).toNat = 2 ^ 32 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have h3 : lo1 &&& mask160.2.1 = lo1 := by
    rw [hm3, ← UInt64.toNat_inj, UInt64.toNat_and,
      show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt lo1.toBitVec.isLt
  have h4 : lo0 &&& mask160.2.2 = lo0 := by
    rw [hm4, ← UInt64.toNat_inj, UInt64.toNat_and,
      show (0xffffffffffffffff : UInt64).toNat = 2 ^ 64 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt lo0.toBitVec.isLt
  exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)

end Blanc.Lift
