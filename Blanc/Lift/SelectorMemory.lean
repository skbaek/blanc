import Blanc.Lift.UniswapV4.PositionManager.DelegateSite
import Blanc.Lift.WordBits

/-! # Four-byte selectors packed into a memory word -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- The low 28 bytes of the first word belong to the arguments. -/
theorem selector_high_bytes (sel old : U256) :
    (U256.or (U256.and sel (Nat.toU256 ((2 ^ 32 - 1) * 2 ^ 224)))
      (U256.and (Nat.toU256 (2 ^ 224 - 1)) old)).toNat >>> 224 = sel.toNat >>> 224 := by
  rw [U256.toNat_or, U256.toNat_and, U256.toNat_and, Nat.shiftRight_or_distrib,
    Nat.shiftRight_and_distrib, Nat.shiftRight_and_distrib,
    show (Nat.toU256 (2 ^ 224 - 1)).toNat >>> 224 = 0 from by decide,
    Nat.zero_and, Nat.or_zero,
    show (Nat.toU256 ((2 ^ 32 - 1) * 2 ^ 224)).toNat >>> 224 = 2 ^ 32 - 1 from by decide,
    Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  have := U256.toNat_lt sel
  omega

/-- Read the selector of a call from the first full memory word. -/
theorem Memory.selector_of_wordAt (m : Memory) {i n s : Nat} (full : 32 ≤ n)
    (bound : s < 2 ^ 32) (top : (m.wordAt i).toNat >>> 224 = s) :
    calldataSelector (m.read i n).1 = s := by
  apply UniswapV4.PositionManager.DelegateSite.calldataSelector_of_word bound
  have first : (m.read i n).1.sliceD 0 32 0 = (m.read i 32).1 := by
    unfold List.sliceD
    rw [List.drop_zero, List.takeD_eq_take 0 (by rw [Memory.read_length]; exact full)]
    conv => lhs; rw [show n = 32 + (n - 32) by omega, Memory.read_append,
      List.take_left' (Memory.read_length _ _ _)]
  rw [first]
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, U256.toNat_toU256_of_lt (by omega)]
  exact top

end Blanc.Lift
