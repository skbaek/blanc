import Blanc.Lift.CalldataSelectorWord
import Blanc.Lift.WordBits
import Mathlib.Data.List.Basic

/-! # Four-byte selectors packed into a memory word -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A calldata selector is a four-byte number. -/
theorem calldataSelector_lt (cd : Bytes) : calldataSelector cd < 2 ^ 32 := by
  have hlen : ((cd ++ List.replicate 4 0).take 4).length = 4 := by
    rw [List.length_take, List.length_append, List.length_replicate]
    omega
  obtain ⟨b0, b1, b2, b3, hbytes⟩ := List.length_eq_four.mp hlen
  unfold calldataSelector
  rw [hbytes]
  change (Bytes.toU256.go 0 0 0 0 [0, 0, 0, 0, b0, b1, b2, b3]).toNat < _
  rw [Bytes.toU256_go_eight, UInt64.ofBytes_eq_halves]
  have hw (z : UInt32) : z.toUInt64.toNat = z.toNat := rfl
  simpa only [hw, show UInt32.ofBytes 0 0 0 0 = 0 from rfl, U256.toNat, U128.toNat,
    show (0 : UInt32).toUInt64 <<< 32 = 0 from rfl, UInt64.zero_or, Nat.zero_shiftLeft, Nat.zero_or,
    show (0 : UInt64).toNat = 0 from rfl] using UInt32.toNat_lt (UInt32.ofBytes b0 b1 b2 b3)

/-- Recover the calldata selector from the dispatcher's shifted first word. -/
theorem calldataSelector_of_word {cd : Bytes} {n : Nat} (hn : n < 2 ^ 32)
    (h : Bytes.toU256 (cd.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat = Nat.toU256 n) :
    calldataSelector cd = n := by
  change Bytes.toU256 (cd.sliceD 0 32 0) >>> 0xe0 = Nat.toU256 n at h
  have bound := calldataSelector_lt cd
  have hword := calldataSelectorWord_shr (cd := cd) rfl bound
  have heq := congrArg U256.toNat (hword.symm.trans h)
  rwa [U256.toNat_toU256_of_lt (by omega), U256.toNat_toU256_of_lt (by omega)] at heq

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
  apply calldataSelector_of_word bound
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
