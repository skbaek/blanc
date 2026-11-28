import Jaune.WordRepresentation

/-!
# Bitwise operations on Jaune's limbed words, read as numbers

Jaune's `U128` and `U256` are pairs of limbs and their `|||`, `&&&`, `>>>` and `<<<` act limb by
limb. Jaune states the numeric reading of `+`, `-`, `*`, `/` and `%` (`U256.toNat_add`, ...,
`Jaune.WordRepresentation`) but not of these. This module states, by bit extensionality over the
limbs: `toNat` of `or` and `and` (`U128`, `U256`), of a right shift (`U128`, `U256`) and of a left
shift (`U128` only), and the `WordRepresentation.encode` forms `encode_or`, `encode_and`,
`encode_shiftRight`; with them a bytecode computation in limbed words reads as the `BitVec 256`
or `Nat` transcription a specification states. It also holds `U256.add_assoc` and
`U256.and_comm`, which Jaune does not state.
-/

namespace Blanc.Lift.WordBits

open Jaune

/-- Addition of words is associative (Jaune states commutativity only). -/
theorem U256.add_assoc (x y z : U256) : x + y + z = x + (y + z) := by
  apply U256.toNat_inj
  rw [U256.toNat_add, U256.toNat_add, U256.toNat_add, U256.toNat_add]
  simp only [Nat.lowBits]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

/-- `AND` of words is commutative. -/
theorem U256.and_comm (x y : U256) : x &&& y = y &&& x := by
  rcases x with ⟨⟨a3, a2⟩, ⟨a1, a0⟩⟩
  rcases y with ⟨⟨b3, b2⟩, ⟨b1, b0⟩⟩
  change (⟨⟨a3 &&& b3, a2 &&& b2⟩, ⟨a1 &&& b1, a0 &&& b0⟩⟩ : U256) =
    ⟨⟨b3 &&& a3, b2 &&& a2⟩, ⟨b1 &&& a1, b0 &&& a0⟩⟩
  rw [UInt64.and_comm a3, UInt64.and_comm a2, UInt64.and_comm a1, UInt64.and_comm a0]

/-- The bits of a joined pair of limbs. -/
theorem testBit_join {a b k i : Nat} (hb : b < 2 ^ k) :
    ((a <<< k) ||| b).testBit i = if i < k then b.testBit i else a.testBit (i - k) := by
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : i < k
  · rw [if_pos hi]
    have : ¬ (k ≤ i) := by omega
    simp only [ge_iff_le, this, decide_false, Bool.false_and, Bool.false_or]
  · rw [if_neg hi]
    have hk : k ≤ i := by omega
    have hbf : b.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hk))
    simp only [ge_iff_le, hk, decide_true, Bool.true_and, hbf, Bool.or_false]

theorem U128.toNat_or (x y : U128) : (x ||| y).toNat = x.toNat ||| y.toNat := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change ((a ||| c).toNat <<< 64 ||| (b ||| d).toNat) =
    ((a.toNat <<< 64) ||| b.toNat) ||| ((c.toNat <<< 64) ||| d.toNat)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_join (UInt64.toNat_lt _), Nat.testBit_or, testBit_join (UInt64.toNat_lt _),
    testBit_join (UInt64.toNat_lt _), UInt64.toNat_or, UInt64.toNat_or]
  split <;> simp only [Nat.testBit_or]

theorem U128.toNat_and (x y : U128) : (x &&& y).toNat = x.toNat &&& y.toNat := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change ((a &&& c).toNat <<< 64 ||| (b &&& d).toNat) =
    ((a.toNat <<< 64) ||| b.toNat) &&& ((c.toNat <<< 64) ||| d.toNat)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_join (UInt64.toNat_lt _), Nat.testBit_and, testBit_join (UInt64.toNat_lt _),
    testBit_join (UInt64.toNat_lt _), UInt64.toNat_and, UInt64.toNat_and]
  split <;> simp only [Nat.testBit_and]

theorem U256.toNat_or (x y : U256) : (x ||| y).toNat = x.toNat ||| y.toNat := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change ((a ||| c).toNat <<< 128 ||| (b ||| d).toNat) =
    ((a.toNat <<< 128) ||| b.toNat) ||| ((c.toNat <<< 128) ||| d.toNat)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_join U128.toNat_lt, Nat.testBit_or, testBit_join U128.toNat_lt,
    testBit_join U128.toNat_lt, U128.toNat_or, U128.toNat_or]
  split <;> simp only [Nat.testBit_or]

theorem U256.toNat_and (x y : U256) : (x &&& y).toNat = x.toNat &&& y.toNat := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change ((a &&& c).toNat <<< 128 ||| (b &&& d).toNat) =
    ((a.toNat <<< 128) ||| b.toNat) &&& ((c.toNat <<< 128) ||| d.toNat)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_join U128.toNat_lt, Nat.testBit_and, testBit_join U128.toNat_lt,
    testBit_join U128.toNat_lt, U128.toNat_and, U128.toNat_and]
  split <;> simp only [Nat.testBit_and]

theorem U128.toNat_pair (a b : UInt64) :
    U128.toNat ((a, b) : UInt64 × UInt64) = (a.toNat <<< 64) ||| b.toNat := rfl

theorem U128.shiftRight_eq (a b : UInt64) (os : Nat) :
    U128.toNat (U128.shiftRight (a, b) os) =
      if os = 0 then (a.toNat <<< 64) ||| b.toNat
      else if os < 64 then ((a >>> os.toUInt64).toNat <<< 64) |||
        ((a <<< (64 - os).toUInt64) ||| (b >>> os.toUInt64)).toNat
      else if os < 128 then ((0 : UInt64).toNat <<< 64) ||| (a >>> (os - 64).toUInt64).toNat
      else (0 : Nat) := by
  unfold U128.shiftRight
  by_cases h0 : os = 0 <;> by_cases h64 : os < 64 <;> by_cases h128 : os < 128 <;>
    simp only [h0, h64, h128, ↓reduceIte] <;> rfl

theorem toNat_toUInt64_of_lt {n : Nat} (h : n < 64) : n.toUInt64.toNat = n := by
  exact Nat.mod_eq_of_lt (by omega)

theorem U128.toNat_shiftRight (x : U128) (os : Nat) : (x >>> os).toNat = x.toNat >>> os := by
  rcases x with ⟨a, b⟩
  change (U128.shiftRight (a, b) os).toNat = ((a.toNat <<< 64) ||| b.toNat) >>> os
  rw [U128.shiftRight_eq]
  split_ifs with h0 h64 h128
  · subst h0; rfl
  · rw [UInt64.toNat_or, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight,
      toNat_toUInt64_of_lt h64, toNat_toUInt64_of_lt (by omega : 64 - os < 64),
      Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (by omega : 64 - os < 64)]
    apply Nat.eq_of_testBit_eq
    intro i
    have hlo : ((a.toNat <<< (64 - os)) % 2 ^ 64 ||| b.toNat >>> os) < 2 ^ 64 :=
      Nat.or_lt_two_pow (Nat.mod_lt _ (by positivity))
        (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) (UInt64.toNat_lt _))
    rw [testBit_join hlo, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      testBit_join (UInt64.toNat_lt _)]
    by_cases hi : i < 64
    · rw [if_pos hi, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight]
      by_cases hio : os + i < 64
      · rw [if_pos hio]
        have : ¬ (64 - os ≤ i) := by omega
        simp only [hi, decide_true, ge_iff_le, this, decide_false, Bool.false_and, Bool.and_false,
          Bool.false_or]
      · rw [if_neg hio]
        have hbf : b.toNat.testBit (os + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        have : 64 - os ≤ i := by omega
        rw [show i - (64 - os) = os + i - 64 by omega]
        simp only [hi, decide_true, ge_iff_le, this, Bool.true_and, hbf, Bool.or_false]
    · rw [if_neg hi, if_neg (by omega), show os + i - 64 = os + (i - 64) by omega]
  · rw [UInt64.toNat_shiftRight, toNat_toUInt64_of_lt (by omega : os - 64 < 64),
      Nat.mod_eq_of_lt (by omega : os - 64 < 64)]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight, testBit_join (UInt64.toNat_lt _), if_neg (by omega),
      show (0 : UInt64).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, Nat.testBit_shiftRight,
      show os + i - 64 = os - 64 + i by omega]
  · have hlt : ((a.toNat <<< 64) ||| b.toNat) < 2 ^ os :=
      Nat.lt_of_lt_of_le (U128.toNat_lt (x := (a, b))) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

theorem U128.shiftLeft_eq (a b : UInt64) (os : Nat) :
    U128.toNat (U128.shiftLeft (a, b) os) =
      if os = 0 then (a.toNat <<< 64) ||| b.toNat
      else if os < 64 then (((a <<< os.toUInt64) ||| (b >>> (64 - os).toUInt64)).toNat <<< 64) |||
        (b <<< os.toUInt64).toNat
      else if os < 128 then ((b <<< (os - 64).toUInt64).toNat <<< 64) ||| (0 : UInt64).toNat
      else (0 : Nat) := by
  unfold U128.shiftLeft
  by_cases h0 : os = 0 <;> by_cases h64 : os < 64 <;> by_cases h128 : os < 128 <;>
    simp only [h0, h64, h128, ↓reduceIte] <;> rfl

theorem U128.toNat_shiftLeft (x : U128) (os : Nat) :
    (x <<< os).toNat = (x.toNat <<< os) % 2 ^ 128 := by
  rcases x with ⟨a, b⟩
  change (U128.shiftLeft (a, b) os).toNat = (((a.toNat <<< 64) ||| b.toNat) <<< os) % 2 ^ 128
  rw [U128.shiftLeft_eq]
  have hx : ((a.toNat <<< 64) ||| b.toNat) < 2 ^ 128 := U128.toNat_lt (x := (a, b))
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  split_ifs with h0 h64 h128
  · subst h0
    rw [Nat.sub_zero]
    by_cases hi : i < 128
    · simp only [hi, decide_true, ge_iff_le, Nat.zero_le, Bool.true_and]
    · simp only [hi, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft,
      toNat_toUInt64_of_lt h64, toNat_toUInt64_of_lt (by omega : 64 - os < 64),
      Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt (by omega : 64 - os < 64),
      testBit_join (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hi : i < 64
    · rw [if_pos hi]
      by_cases hio : os ≤ i
      · rw [testBit_join (UInt64.toNat_lt _), if_pos (by omega)]
        simp only [hi, decide_true, ge_iff_le, hio, Bool.true_and, show i < 128 by omega]
      · simp only [hi, decide_true, ge_iff_le, hio, decide_false, Bool.and_false, Bool.false_and]
    · rw [if_neg hi, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, testBit_join (UInt64.toNat_lt _)]
      by_cases hi2 : i < 128
      · have hio : os ≤ i := by omega
        by_cases h3 : i - os < 64
        · rw [if_pos h3]
          by_cases h4 : os ≤ i - 64
          · simp only [hi2, decide_true, ge_iff_le, hio, Bool.true_and, show i - 64 < 64 by omega, h4]
            have hbz : b.toNat.testBit (64 - os + (i - 64)) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _)
                (Nat.pow_le_pow_right (by omega) (by omega)))
            rw [hbz, Bool.or_false]
            omega
          · simp only [hi2, decide_true, ge_iff_le, hio, Bool.true_and, show i - 64 < 64 by omega, h4,
              decide_false, Bool.false_and, Bool.false_or, show 64 - os + (i - 64) = i - os by omega]
        · rw [if_neg h3]
          simp only [hi2, decide_true, ge_iff_le, hio, Bool.true_and, show i - 64 < 64 by omega,
            show os ≤ i - 64 by omega, show i - 64 - os = i - os - 64 by omega]
          have hbz : b.toNat.testBit (64 - os + (i - 64)) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _)
              (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [hbz, Bool.or_false]
      · simp only [hi2, decide_false, Bool.false_and, show ¬ (i - 64 < 64) by omega, Bool.false_or]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _)
          (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [UInt64.toNat_shiftLeft, toNat_toUInt64_of_lt (by omega : os - 64 < 64),
      Nat.mod_eq_of_lt (by omega : os - 64 < 64), show (0 : UInt64).toNat = 0 from rfl,
      Nat.or_zero, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hi : i < 128
    · by_cases hio : os ≤ i
      · rw [testBit_join (UInt64.toNat_lt _), if_pos (by omega)]
        simp only [hi, decide_true, ge_iff_le, show 64 ≤ i by omega, hio, Bool.true_and,
          show i - 64 < 64 by omega, show os - 64 ≤ i - 64 by omega,
          show i - 64 - (os - 64) = i - os by omega]
      · simp only [hi, decide_true, ge_iff_le, hio, decide_false, Bool.and_false, Bool.false_and]
        by_cases h64' : 64 ≤ i
        · simp only [h64', decide_true, Bool.true_and, show i - 64 < 64 by omega,
            show ¬ (os - 64 ≤ i - 64) by omega, decide_false, Bool.false_and]
        · simp only [h64', decide_false, Bool.false_and]
    · simp only [hi, decide_false, Bool.false_and]
      by_cases h64' : 64 ≤ i
      · simp only [h64', decide_true, Bool.true_and, show ¬ (i - 64 < 64) by omega, decide_false,
          Bool.false_and]
      · simp only [h64', decide_false, Bool.false_and]
  · rw [Nat.zero_testBit]
    by_cases hi : i < 128
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hio : os ≤ i
      · omega
      · simp only [ge_iff_le, hio, decide_false, Bool.false_and]
    · simp only [hi, decide_false, Bool.false_and]

theorem U256.shiftRight_eq (a b : U128) (os : Nat) :
    U256.toNat (U256.shiftRight (a, b) os) =
      if os = 0 then (a.toNat <<< 128) ||| b.toNat
      else if os < 128 then ((a >>> os).toNat <<< 128) |||
        ((a <<< (128 - os)) ||| (b >>> os)).toNat
      else if os < 256 then ((0 : U128).toNat <<< 128) ||| (a >>> (os - 128)).toNat
      else (0 : Nat) := by
  unfold U256.shiftRight
  by_cases h0 : os = 0 <;> by_cases h128 : os < 128 <;> by_cases h256 : os < 256 <;>
    simp only [h0, h128, h256, ↓reduceIte] <;> rfl

/-- **A right shift of a word is the right shift of its number.** -/
theorem U256.toNat_shiftRight (x : U256) (os : Nat) : (x >>> os).toNat = x.toNat >>> os := by
  rcases x with ⟨a, b⟩
  change (U256.shiftRight (a, b) os).toNat = ((a.toNat <<< 128) ||| b.toNat) >>> os
  rw [U256.shiftRight_eq]
  split_ifs with h0 h128 h256
  · subst h0; rfl
  · rw [U128.toNat_or, U128.toNat_shiftRight, U128.toNat_shiftLeft, U128.toNat_shiftRight]
    apply Nat.eq_of_testBit_eq
    intro i
    have hlo : ((a.toNat <<< (128 - os)) % 2 ^ 128 ||| b.toNat >>> os) < 2 ^ 128 :=
      Nat.or_lt_two_pow (Nat.mod_lt _ (by positivity))
        (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) U128.toNat_lt)
    rw [testBit_join hlo, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
      testBit_join U128.toNat_lt]
    by_cases hi : i < 128
    · rw [if_pos hi, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight]
      by_cases hio : os + i < 128
      · rw [if_pos hio]
        have : ¬ (128 - os ≤ i) := by omega
        simp only [hi, decide_true, ge_iff_le, this, decide_false, Bool.false_and, Bool.and_false,
          Bool.false_or]
      · rw [if_neg hio]
        have hbf : b.toNat.testBit (os + i) = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le U128.toNat_lt
            (Nat.pow_le_pow_right (by omega) (by omega)))
        have : 128 - os ≤ i := by omega
        rw [show i - (128 - os) = os + i - 128 by omega]
        simp only [hi, decide_true, ge_iff_le, this, Bool.true_and, hbf, Bool.or_false]
    · rw [if_neg hi, if_neg (by omega), show os + i - 128 = os + (i - 128) by omega]
  · rw [U128.toNat_shiftRight]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_shiftRight, testBit_join U128.toNat_lt, if_neg (by omega),
      show (0 : U128).toNat = 0 from rfl, Nat.zero_shiftLeft, Nat.zero_or, Nat.testBit_shiftRight,
      show os + i - 128 = os - 128 + i by omega]
  · have hlt : ((a.toNat <<< 128) ||| b.toNat) < 2 ^ os :=
      Nat.lt_of_lt_of_le (U256.toNat_lt (a, b)) (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]

/-! ### The same operations through `WordRepresentation.encode` -/

open WordRepresentation in
theorem encode_or (x y : U256) : encode (U256.or x y) = encode x ||| encode y := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_or, encode_toNat, encode_toNat]
  exact U256.toNat_or x y

open WordRepresentation in
theorem encode_and (x y : U256) : encode (U256.and x y) = encode x &&& encode y := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_and, encode_toNat, encode_toNat]
  exact U256.toNat_and x y

open WordRepresentation in
theorem encode_shiftRight (x z : U256) : encode (x >>> z.toNat) = encode x >>> (encode z).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_ushiftRight, encode_toNat, encode_toNat, U256.toNat_shiftRight]

end Blanc.Lift.WordBits
