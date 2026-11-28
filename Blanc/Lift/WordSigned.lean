import Blanc.Lift.WordBits
import Mathlib.Data.Nat.Bitwise

/-!
# Signed and remaining bitwise operations on Jaune's limbed words

Jaune's `WordRepresentation` reads `+`, `-`, `*` and `%` of a `U256` through `encode` as the
`BitVec 256` operations, and `Blanc.Lift.WordBits` adds `|||`, `&&&` and `>>>`. This module adds
the rest that a Solidity tick computation uses: `~~~` (`NOT`), `<<<` (`SHL`), unsigned `/`,
negation, `SDIV`, `SMOD`, `SAR`, `SLT`, `SGT`, `BYTE` and `SIGNEXTEND`. Each is stated as the
`BitVec 256` operation (`encode_*`), or, where the EVM and `BitVec` differ at a zero divisor, as
the signed integer `(encode x).toInt` (`sI`), so that a bytecode computation reads as the integer
specification (`Blanc.CL.evmSDiv`, `Blanc.CL.evmSMod`, `Blanc.CL.wrapI`) it implements.
-/

namespace Blanc.Lift.WordBits

open Jaune Jaune.WordRepresentation

/-! ### Limbs -/

theorem U128.toNat_eq (x : U128) : x.toNat = x.1.toNat * 2 ^ 64 + x.2.toNat := by
  change (x.1.toNat <<< 64) ||| x.2.toNat = _
  rw [← Nat.shiftLeft_add_eq_or_of_lt (UInt64.toNat_lt _), Nat.shiftLeft_eq]

theorem U256.toNat_eq (x : U256) : x.toNat = x.1.toNat * 2 ^ 128 + x.2.toNat := by
  change (x.1.toNat <<< 128) ||| x.2.toNat = _
  rw [← Nat.shiftLeft_add_eq_or_of_lt U128.toNat_lt, Nat.shiftLeft_eq]

theorem U256.toNat_lt' (x : U256) : x.toNat < 2 ^ 256 := U256.toNat_lt x

theorem U256.ext_toNat {x y : U256} (h : x.toNat = y.toNat) : x = y := U256.toNat_inj x y h

theorem encode_inj {x y : U256} (h : encode x = encode y) : x = y := by
  rw [← decode_encode x, h, decode_encode]

/-! ### `NOT` -/

theorem U128.toNat_not (x : U128) : (~~~x).toNat = 2 ^ 128 - 1 - x.toNat := by
  rw [U128.toNat_eq, U128.toNat_eq]
  change (~~~x.1).toNat * 2 ^ 64 + (~~~x.2).toNat = _
  rw [UInt64.toNat_not, UInt64.toNat_not]
  have := UInt64.toNat_lt x.1
  have := UInt64.toNat_lt x.2
  change (2 ^ 64 - 1 - x.1.toNat) * 2 ^ 64 + (2 ^ 64 - 1 - x.2.toNat) = _
  omega

theorem U256.toNat_not (x : U256) : (~~~x).toNat = 2 ^ 256 - 1 - x.toNat := by
  rw [U256.toNat_eq, U256.toNat_eq]
  change (~~~x.1).toNat * 2 ^ 128 + (~~~x.2).toNat = _
  rw [U128.toNat_not, U128.toNat_not]
  have := U128.toNat_lt (x := x.1)
  have := U128.toNat_lt (x := x.2)
  omega

theorem encode_not (x : U256) : encode (~~~x) = ~~~encode x := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_not, encode_toNat, U256.toNat_not]

/-! ### `XOR` -/

theorem U128.toNat_xor (x y : U128) : (x ^^^ y).toNat = x.toNat ^^^ y.toNat := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change ((a ^^^ c).toNat <<< 64 ||| (b ^^^ d).toNat) =
    ((a.toNat <<< 64) ||| b.toNat) ^^^ ((c.toNat <<< 64) ||| d.toNat)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_join (UInt64.toNat_lt _), Nat.testBit_xor, testBit_join (UInt64.toNat_lt _),
    testBit_join (UInt64.toNat_lt _), UInt64.toNat_xor, UInt64.toNat_xor]
  split <;> simp only [Nat.testBit_xor]

theorem U256.toNat_xor (x y : U256) : (x ^^^ y).toNat = x.toNat ^^^ y.toNat := by
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  change ((a ^^^ c).toNat <<< 128 ||| (b ^^^ d).toNat) =
    ((a.toNat <<< 128) ||| b.toNat) ^^^ ((c.toNat <<< 128) ||| d.toNat)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_join U128.toNat_lt, Nat.testBit_xor, testBit_join U128.toNat_lt,
    testBit_join U128.toNat_lt, U128.toNat_xor, U128.toNat_xor]
  split <;> simp only [Nat.testBit_xor]

theorem encode_xor (x y : U256) : encode (U256.xor x y) = encode x ^^^ encode y := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_xor, encode_toNat, encode_toNat]
  exact U256.toNat_xor x y

/-! ### `SHL` -/

theorem U256.shiftLeft_eq (a b : U128) (os : Nat) :
    U256.toNat (U256.shiftLeft (a, b) os) =
      if os = 0 then (a.toNat <<< 128) ||| b.toNat
      else if os < 128 then (((a <<< os) ||| (b >>> (128 - os))).toNat <<< 128) |||
        (b <<< os).toNat
      else if os < 256 then ((b <<< (os - 128)).toNat <<< 128) ||| (0 : U128).toNat
      else (0 : Nat) := by
  unfold U256.shiftLeft
  by_cases h0 : os = 0 <;> by_cases h128 : os < 128 <;> by_cases h256 : os < 256 <;>
    simp only [h0, h128, h256, ↓reduceIte] <;> rfl

/-- **A left shift of a word is the left shift of its number, cut to 256 bits.** -/
theorem U256.toNat_shiftLeft (x : U256) (os : Nat) :
    (x <<< os).toNat = (x.toNat <<< os) % 2 ^ 256 := by
  rcases x with ⟨a, b⟩
  change (U256.shiftLeft (a, b) os).toNat = (((a.toNat <<< 128) ||| b.toNat) <<< os) % 2 ^ 256
  rw [U256.shiftLeft_eq]
  have hx : ((a.toNat <<< 128) ||| b.toNat) < 2 ^ 256 := U256.toNat_lt (a, b)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
  split_ifs with h0 h128 h256
  · subst h0
    rw [Nat.sub_zero]
    by_cases hi : i < 256
    · simp only [hi, decide_true, ge_iff_le, Nat.zero_le, Bool.true_and]
    · simp only [hi, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [U128.toNat_or, U128.toNat_shiftLeft, U128.toNat_shiftRight, U128.toNat_shiftLeft,
      testBit_join (Nat.mod_lt _ (by positivity)), Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hi : i < 128
    · rw [if_pos hi]
      by_cases hio : os ≤ i
      · rw [testBit_join U128.toNat_lt, if_pos (by omega)]
        simp only [hi, decide_true, ge_iff_le, hio, Bool.true_and, show i < 256 by omega]
      · simp only [hi, decide_true, ge_iff_le, hio, decide_false, Bool.and_false, Bool.false_and]
    · rw [if_neg hi, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_shiftRight, testBit_join U128.toNat_lt]
      by_cases hi2 : i < 256
      · have hio : os ≤ i := by omega
        by_cases h3 : i - os < 128
        · rw [if_pos h3]
          by_cases h4 : os ≤ i - 128
          · simp only [hi2, decide_true, ge_iff_le, hio, Bool.true_and, show i - 128 < 128 by omega, h4]
            have hbz : b.toNat.testBit (128 - os + (i - 128)) = false :=
              Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le U128.toNat_lt
                (Nat.pow_le_pow_right (by omega) (by omega)))
            rw [hbz, Bool.or_false]
            omega
          · simp only [hi2, decide_true, ge_iff_le, hio, Bool.true_and, show i - 128 < 128 by omega, h4,
              decide_false, Bool.false_and, Bool.false_or, show 128 - os + (i - 128) = i - os by omega]
        · rw [if_neg h3]
          simp only [hi2, decide_true, ge_iff_le, hio, Bool.true_and, show i - 128 < 128 by omega,
            show os ≤ i - 128 by omega, show i - 128 - os = i - os - 128 by omega]
          have hbz : b.toNat.testBit (128 - os + (i - 128)) = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le U128.toNat_lt
              (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [hbz, Bool.or_false]
      · simp only [hi2, decide_false, Bool.false_and, show ¬ (i - 128 < 128) by omega, Bool.false_or]
        exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le U128.toNat_lt
          (Nat.pow_le_pow_right (by omega) (by omega)))
  · rw [U128.toNat_shiftLeft, show (0 : U128).toNat = 0 from rfl,
      Nat.or_zero, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft]
    by_cases hi : i < 256
    · by_cases hio : os ≤ i
      · rw [testBit_join U128.toNat_lt, if_pos (by omega)]
        simp only [hi, decide_true, ge_iff_le, show 128 ≤ i by omega, hio, Bool.true_and,
          show i - 128 < 128 by omega, show os - 128 ≤ i - 128 by omega,
          show i - 128 - (os - 128) = i - os by omega]
      · simp only [hi, decide_true, ge_iff_le, hio, decide_false, Bool.and_false, Bool.false_and]
        by_cases h64' : 128 ≤ i
        · simp only [h64', decide_true, Bool.true_and, show i - 128 < 128 by omega,
            show ¬ (os - 128 ≤ i - 128) by omega, decide_false, Bool.false_and]
        · simp only [h64', decide_false, Bool.false_and]
    · simp only [hi, decide_false, Bool.false_and]
      by_cases h64' : 128 ≤ i
      · simp only [h64', decide_true, Bool.true_and, show ¬ (i - 128 < 128) by omega, decide_false,
          Bool.false_and]
      · simp only [h64', decide_false, Bool.false_and]
  · rw [Nat.zero_testBit]
    by_cases hi : i < 256
    · simp only [hi, decide_true, Bool.true_and]
      by_cases hio : os ≤ i
      · omega
      · simp only [ge_iff_le, hio, decide_false, Bool.false_and]
    · simp only [hi, decide_false, Bool.false_and]

theorem encode_shiftLeft (x z : U256) : encode (x <<< z.toNat) = encode x <<< (encode z).toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_shiftLeft, encode_toNat, encode_toNat, U256.toNat_shiftLeft]

/-! ### The sign bit, negation and unsigned division -/

theorem UInt64.highBit_iff (a : UInt64) : a.highBit = decide (2 ^ 63 ≤ a.toNat) := by
  unfold UInt64.highBit
  have h : (a &&& 0x8000000000000000).toNat = (a.toNat.testBit 63).toNat * 2 ^ 63 := by
    rw [UInt64.toNat_and, show (0x8000000000000000 : UInt64).toNat = 2 ^ 63 from rfl,
      Nat.and_two_pow]
  have ha := UInt64.toNat_lt a
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  by_cases hb : 2 ^ 63 ≤ a.toNat
  · have h1 : a.toNat / 2 ^ 63 % 2 = 1 := by omega
    rw [decide_eq_true hb]
    simp only [h1, decide_true, Bool.toNat_true, Nat.one_mul] at h
    simp only [bne_iff_ne, ne_eq]
    intro h0; rw [h0] at h; exact absurd h (by decide)
  · have h1 : ¬ a.toNat / 2 ^ 63 % 2 = 1 := by omega
    rw [decide_eq_false hb]
    simp only [h1, decide_false, Bool.toNat_false, Nat.zero_mul] at h
    simp only [bne_eq_false_iff_eq]
    exact UInt64.toNat_inj.mp h

theorem U256.highBit_iff (x : U256) : x.highBit = decide (2 ^ 255 ≤ x.toNat) := by
  change x.1.1.highBit = _
  rw [UInt64.highBit_iff, U256.toNat_eq, U128.toNat_eq]
  have := UInt64.toNat_lt x.1.2
  have := U128.toNat_lt (x := x.2)
  have := UInt64.toNat_lt x.1.1
  by_cases h : 2 ^ 63 ≤ x.1.1.toNat
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

theorem msb_encode (x : U256) : (encode x).msb = x.highBit := by
  rw [BitVec.msb_eq_decide, encode_toNat, U256.highBit_iff]

theorem encode_neg (x : U256) : encode (U256.neg x) = -encode x := by
  unfold U256.neg
  rw [encode_add, encode_not, BitVec.neg_eq_not_add]
  rfl

theorem encode_div (x y : U256) : encode (x / y) = encode x / encode y := by
  apply BitVec.eq_of_toNat_eq
  rw [encode_toNat, BitVec.toNat_udiv, encode_toNat, encode_toNat]
  by_cases hy : y = 0
  · subst hy
    change (U256.divMod x 0).1.toNat = _
    unfold U256.divMod
    rw [if_pos rfl, show (0 : U256).toNat = 0 from rfl, Nat.div_zero]
  · change (U256.divMod x y).1.toNat = _
    unfold U256.divMod
    rw [if_neg hy, U256.toNat_toU256_of_lt
      (lt_of_le_of_lt (Nat.div_le_self _ _) (U256.toNat_lt x))]

theorem encode_signedMin : encode U256.signedMin = BitVec.intMin 256 := by decide

theorem encode_negOne : encode U256.negOne = -1#256 := by decide

theorem encode_eq_zero {x : U256} : encode x = 0 ↔ x = 0 :=
  ⟨fun h => encode_inj (h.trans encode_zero.symm), fun h => h ▸ encode_zero⟩

/-! ### `SDIV` and `SMOD` -/

theorem encode_sdiv (x y : U256) : encode (U256.sdiv x y) = (encode x).sdiv (encode y) := by
  unfold U256.sdiv
  by_cases hy : y = 0
  · subst hy
    rw [if_pos rfl, encode_zero]
    exact BitVec.sdiv_zero.symm
  rw [if_neg hy]
  by_cases hm : x = U256.signedMin ∧ y = U256.negOne
  · rw [if_pos hm, hm.1, hm.2, encode_signedMin, encode_negOne, BitVec.intMin_sdiv_neg_one]
  rw [if_neg hm, BitVec.sdiv_eq, msb_encode, msb_encode]
  unfold U256.isNegative
  cases x.highBit <;> cases y.highBit <;>
    simp only [encode_neg, encode_div] <;> rfl

theorem encode_abs (x : U256) :
    encode (U256.abs x) = if x.highBit then -encode x else encode x := by
  unfold U256.abs U256.isNegative
  cases x.highBit
  · rfl
  · simp only [ite_true, encode_neg]

theorem encode_smod (x y : U256) :
    encode (U256.smod x y) = if y = 0 then 0 else (encode x).srem (encode y) := by
  unfold U256.smod
  by_cases hy : y = 0
  · rw [if_pos hy, if_pos hy, encode_zero]
  rw [if_neg hy, if_neg hy]
  have hy' : encode y ≠ 0 := fun h => hy (encode_eq_zero.mp h)
  have hay : encode (U256.abs y) ≠ 0 := by
    rw [encode_abs]
    split
    · exact fun h => hy' (BitVec.neg_eq_zero_iff.mp h)
    · exact hy'
  have hrem : ∀ a b : U256, encode b ≠ 0 → encode (a % b) = encode a % encode b := by
    intro a b hb
    rw [encode_remainder]
    unfold remainder
    rw [if_neg hb]
  rw [BitVec.srem_eq, msb_encode, msb_encode]
  unfold U256.isNegative
  cases hx : x.highBit <;> cases hyb : y.highBit <;>
    simp only [hrem _ _ hay, encode_abs, hx, hyb, encode_neg, ite_true, Bool.false_eq_true,
      ite_false] <;> rfl

/-- The signed reading of a word: `encode x` as a two's-complement integer. -/
def sI (x : U256) : Int := (encode x).toInt

theorem sI_eq (x : U256) :
    sI x = if x.toNat < 2 ^ 255 then (x.toNat : Int) else (x.toNat : Int) - 2 ^ 256 := by
  unfold sI
  rw [BitVec.toInt_eq_toNat_cond, encode_toNat]
  by_cases h : x.toNat < 2 ^ 255
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega)]
    norm_num only

theorem sI_bounds (x : U256) : -2 ^ 255 ≤ sI x ∧ sI x < 2 ^ 255 := by
  rw [sI_eq]
  have := U256.toNat_lt x
  split <;> omega

theorem sI_inj {x y : U256} (h : sI x = sI y) : x = y :=
  encode_inj (BitVec.eq_of_toInt_eq h)

theorem sI_eq_zero {x : U256} : sI x = 0 ↔ x = 0 := by
  constructor
  · intro h; exact sI_inj (h.trans rfl)
  · intro h; subst h; rfl

theorem sI_sdiv (x y : U256) :
    sI (U256.sdiv x y) = ((sI x).tdiv (sI y)).bmod (2 ^ 256) := by
  unfold sI
  rw [encode_sdiv, BitVec.toInt_sdiv]

theorem sI_smod (x y : U256) :
    sI (U256.smod x y) = if sI y = 0 then 0 else (sI x).tmod (sI y) := by
  rw [show sI (U256.smod x y) = (encode (U256.smod x y)).toInt from rfl, encode_smod]
  by_cases hy : y = 0
  · rw [if_pos hy, if_pos (sI_eq_zero.mpr hy)]; rfl
  · rw [if_neg hy, if_neg (fun h => hy (sI_eq_zero.mp h)), BitVec.toInt_srem]; rfl

/-! ### `SAR` -/

theorem getLsbD_encode (x : U256) (i : Nat) : (encode x).getLsbD i = (decide (i < 256) && x.toNat.testBit i) := by
  unfold encode
  rw [BitVec.getLsbD_ofNat]

theorem U256.toNat_max : U256.max.toNat = 2 ^ 256 - 1 := by decide

theorem testBit_toNat_ge (x : U256) {i : Nat} (hi : 256 ≤ i) : x.toNat.testBit i = false :=
  Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (U256.toNat_lt x) (Nat.pow_le_pow_right (by omega) hi))

theorem encode_sar (x : U256) (n : Nat) :
    encode (U256.arithmeticShiftRight x n) = (encode x).sshiftRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [getLsbD_encode, BitVec.getLsbD_sshiftRight, getLsbD_encode, msb_encode]
  simp only [hi, decide_true, Bool.true_and, show ¬ (256 ≤ i) by omega, decide_false, Bool.not_false]
  unfold U256.arithmeticShiftRight U256.isNegative
  cases hb : x.highBit
  · simp only [Bool.false_eq_true, ite_false, U256.toNat_shiftRight, Nat.testBit_shiftRight]
    split
    · next h => rw [decide_eq_true h, Bool.true_and]
    · exact testBit_toNat_ge x (by omega)
  · simp only [ite_true]
    rw [U256.toNat_or, U256.toNat_shiftRight, U256.toNat_shiftLeft, U256.toNat_max, Nat.testBit_or,
      Nat.testBit_shiftRight, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
      Nat.testBit_two_pow_sub_one]
    split
    · next h => simp only [hi, h, decide_true, Bool.true_and, ge_iff_le, show ¬ (256 - n ≤ i) by omega,
        decide_false, Bool.false_and, Bool.or_false]
    · rw [testBit_toNat_ge x (by omega)]
      simp only [hi, decide_true, Bool.true_and, ge_iff_le, show 256 - n ≤ i by omega,
        Bool.false_or]
      exact decide_eq_true (by omega)

theorem sI_sar (x : U256) (n : Nat) : sI (U256.arithmeticShiftRight x n) = sI x >>> n := by
  unfold sI
  rw [encode_sar, BitVec.toInt_sshiftRight]

/-! ### `SLT`, `SGT`, `EQ`, `ISZERO` -/

theorem signedLt_iff (x y : U256) : U256.SignedLt x y ↔ sI x < sI y := by
  unfold U256.SignedLt
  have hm : ∀ z : U256, (z &&& (U256.max >>> 1)).toNat = z.toNat % 2 ^ 255 := by
    intro z
    rw [U256.toNat_and,
      U256.toNat_shiftRight, U256.toNat_max,
      show (2 ^ 256 - 1) >>> 1 = 2 ^ 255 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  simp only [U256.lt_iff_toNat_lt_toNat, hm, U256.highBit_iff, sI_eq]
  have hx := U256.toNat_lt x
  have hy := U256.toNat_lt y
  by_cases h1 : 2 ^ 255 ≤ x.toNat <;> by_cases h2 : 2 ^ 255 ≤ y.toNat <;>
    simp only [h1, h2, decide_true, decide_false, show ¬ (true < true) from by decide,
      show ¬ (false < false) from by decide, show ¬ (true < false) from by decide,
      show (false < true) from by decide, Bool.true_eq_false, Bool.false_eq_true, false_and,
      true_and, or_false, false_or, true_or, true_iff, false_iff,
      show ¬ x.toNat < 2 ^ 255 ↔ 2 ^ 255 ≤ x.toNat from Nat.not_lt,
      show ¬ y.toNat < 2 ^ 255 ↔ 2 ^ 255 ≤ y.toNat from Nat.not_lt] <;>
    first
    | (rw [if_neg (by omega), if_neg (by omega)]; omega)
    | (rw [if_neg (by omega), if_pos (by omega)]; omega)
    | (rw [if_pos (by omega), if_pos (by omega)]; omega)
    | (rw [if_pos (by omega), if_neg (by omega)]; omega)

theorem sltCheck_eq (x y : U256) : U256.sltCheck x y = if sI x < sI y then 1 else 0 := by
  unfold U256.sltCheck
  by_cases h : sI x < sI y
  · rw [if_pos ((signedLt_iff x y).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((signedLt_iff x y).mp h')), if_neg h]

theorem sgtCheck_eq (x y : U256) : U256.sgtCheck x y = if sI y < sI x then 1 else 0 := by
  unfold U256.sgtCheck
  by_cases h : sI y < sI x
  · rw [if_pos (show U256.SignedGt x y from (signedLt_iff y x).mpr h), if_pos h]
  · rw [if_neg (show ¬ U256.SignedGt x y from fun h' => h ((signedLt_iff y x).mp h')), if_neg h]

/-! ### The bytes of a word: `BYTE` and `SIGNEXTEND` -/

/-- Byte `j` of `n`, counting from the least significant. -/
def byteNat (n j : Nat) : Nat := n / 2 ^ (8 * j) % 256

theorem byteNat_div (n k j : Nat) : byteNat (n / 2 ^ (8 * k)) j = byteNat n (j + k) := by
  unfold byteNat
  rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.mul_add, Nat.add_comm (8 * k)]

theorem byteNat_mod (n k j : Nat) (hj : j < k) : byteNat (n % 2 ^ (8 * k)) j = byteNat n j := by
  unfold byteNat
  apply Nat.eq_of_testBit_eq
  intro i
  rw [show (256 : Nat) = 2 ^ 8 from rfl, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and, show i + 8 * j < 8 * k by omega]
  · simp only [hi, decide_false, Bool.false_and]

theorem getD_append_lt {xs ys : List UInt8} {i : Nat} (h : i < xs.length) :
    (xs ++ ys).getD i 0 = xs.getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_append_ge {xs ys : List UInt8} {i : Nat} (h : xs.length ≤ i) :
    (xs ++ ys).getD i 0 = ys.getD (i - xs.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem UInt16.toBytes_getD (x : UInt16) {i : Nat} (hi : i < 2) :
    (x.toBytes.getD i 0).toNat = byteNat x.toNat (1 - i) := by
  unfold UInt16.toBytes byteNat
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · simp only [List.getD_cons_zero, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight,
      show (8 : UInt16).toNat % 16 = 8 from rfl, Nat.shiftRight_eq_div_pow]
  · simp only [List.getD_cons_succ, List.getD_cons_zero, UInt16.toNat_toUInt8]
    rw [show 8 * (1 - 1) = 0 from rfl, Nat.pow_zero, Nat.div_one]

theorem UInt32.toBytes_getD (x : UInt32) {i : Nat} (hi : i < 4) :
    (x.toBytes.getD i 0).toNat = byteNat x.toNat (3 - i) := by
  unfold UInt32.toBytes
  by_cases h : i < 2
  · rw [getD_append_lt (by rw [UInt16.length_toBytes]; exact h), UInt16.toBytes_getD _ h,
      UInt32.toNat_toUInt16, UInt32.toNat_shiftRight, show (16 : UInt32).toNat % 32 = 16 from rfl,
      Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 16 = 2 ^ (8 * 2) from rfl,
      byteNat_mod _ _ _ (by omega), byteNat_div, show 1 - i + 2 = 3 - i by omega]
  · rw [getD_append_ge (by rw [UInt16.length_toBytes]; omega), UInt16.toBytes_getD _
      (by rw [UInt16.length_toBytes]; omega), UInt32.toNat_toUInt16, UInt16.length_toBytes,
      show (2 : Nat) ^ 16 = 2 ^ (8 * 2) from rfl, byteNat_mod _ _ _ (by omega),
      show 1 - (i - 2) = 3 - i by omega]

theorem UInt64.toBytes_getD (x : UInt64) {i : Nat} (hi : i < 8) :
    (x.toBytes.getD i 0).toNat = byteNat x.toNat (7 - i) := by
  unfold UInt64.toBytes
  by_cases h : i < 4
  · rw [getD_append_lt (by rw [UInt32.length_toBytes]; exact h), UInt32.toBytes_getD _ h,
      UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, show (32 : UInt64).toNat % 64 = 32 from rfl,
      Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 32 = 2 ^ (8 * 4) from rfl,
      byteNat_mod _ _ _ (by omega), byteNat_div, show 3 - i + 4 = 7 - i by omega]
  · rw [getD_append_ge (by rw [UInt32.length_toBytes]; omega), UInt32.toBytes_getD _
      (by rw [UInt32.length_toBytes]; omega), UInt64.toNat_toUInt32, UInt32.length_toBytes,
      show (2 : Nat) ^ 32 = 2 ^ (8 * 4) from rfl, byteNat_mod _ _ _ (by omega),
      show 3 - (i - 4) = 7 - i by omega]

theorem U128.toBytes_getD (x : U128) {i : Nat} (hi : i < 16) :
    (x.toBytes.getD i 0).toNat = byteNat x.toNat (15 - i) := by
  unfold U128.toBytes
  have hlo := UInt64.toNat_lt x.2
  have e1 : x.toNat / 2 ^ (8 * 8) = x.1.toNat := by
    rw [U128.toNat_eq]; omega
  have e2 : x.toNat % 2 ^ (8 * 8) = x.2.toNat := by
    rw [U128.toNat_eq]; omega
  by_cases h : i < 8
  · rw [getD_append_lt (by rw [UInt64.length_toBytes]; exact h), UInt64.toBytes_getD _ h, ← e1,
      byteNat_div, show 7 - i + 8 = 15 - i by omega]
  · rw [getD_append_ge (by rw [UInt64.length_toBytes]; omega), UInt64.toBytes_getD _
      (by rw [UInt64.length_toBytes]; omega), UInt64.length_toBytes, ← e2,
      byteNat_mod _ _ _ (by omega), show 7 - (i - 8) = 15 - i by omega]

/-- **Byte `i` of a word's big-endian bytes is byte `31 − i` of its number.** -/
theorem U256.toBytes_getD (x : U256) {i : Nat} (hi : i < 32) :
    (x.toBytes.getD i 0).toNat = byteNat x.toNat (31 - i) := by
  unfold U256.toBytes
  have hlo := U128.toNat_lt (x := x.2)
  have e1 : x.toNat / 2 ^ (8 * 16) = x.1.toNat := by
    rw [U256.toNat_eq]; omega
  have e2 : x.toNat % 2 ^ (8 * 16) = x.2.toNat := by
    rw [U256.toNat_eq]; omega
  by_cases h : i < 16
  · rw [getD_append_lt (by rw [U128.length_toBytes]; exact h), U128.toBytes_getD _ h, ← e1,
      byteNat_div, show 15 - i + 16 = 31 - i by omega]
  · rw [getD_append_ge (by rw [U128.length_toBytes]; omega), U128.toBytes_getD _
      (by rw [U128.length_toBytes]; omega), U128.length_toBytes, ← e2,
      byteNat_mod _ _ _ (by omega), show 15 - (i - 16) = 31 - i by omega]

/-- **`BYTE`.** -/
theorem toNat_byte (i y : U256) :
    ((List.getD y.toBytes i.toNat 0).toU256).toNat =
      if i.toNat < 32 then byteNat y.toNat (31 - i.toNat) else 0 := by
  have hu : ∀ b : UInt8, b.toU256.toNat = b.toNat := by
    intro b
    unfold UInt8.toU256 U256.toNat U128.toNat
    simp only [UInt8.toNat_toUInt64, UInt64.toNat_zero, Nat.zero_shiftLeft, Nat.zero_or]
    have hz : ((0 : U128).1.toNat <<< 64 ||| (0 : U128).2.toNat) = 0 := by decide
    rw [hz, Nat.zero_shiftLeft, Nat.zero_or]
  rw [hu]
  split
  · next h => exact U256.toBytes_getD y h
  · next h =>
    rw [List.getD_eq_default _ _ (by rw [U256.length_toBytes]; omega)]
    rfl

theorem UInt8.highBit_iff (a : UInt8) : a.highBit = decide (128 ≤ a.toNat) := by
  unfold UInt8.highBit
  have h : (a &&& 0x80).toNat = (a.toNat.testBit 7).toNat * 2 ^ 7 := by
    rw [UInt8.toNat_and, show (0x80 : UInt8).toNat = 2 ^ 7 from rfl, Nat.and_two_pow]
  have ha := UInt8.toNat_lt a
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  by_cases hb : 128 ≤ a.toNat
  · have h1 : a.toNat / 2 ^ 7 % 2 = 1 := by omega
    rw [decide_eq_true hb]
    simp only [h1, decide_true, Bool.toNat_true, Nat.one_mul] at h
    simp only [bne_iff_ne, ne_eq]
    intro h0; rw [h0] at h; exact absurd h (by decide)
  · have h1 : ¬ a.toNat / 2 ^ 7 % 2 = 1 := by omega
    rw [decide_eq_false hb]
    simp only [h1, decide_false, Bool.toNat_false, Nat.zero_mul] at h
    simp only [bne_eq_false_iff_eq]
    exact UInt8.toNat_inj.mp h

theorem two_pow_sub_one_shiftRight {n : Nat} (hn : n ≤ 256) :
    (2 ^ 256 - 1) >>> (256 - n) = 2 ^ n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one]
  by_cases h : j < n
  · rw [decide_eq_true h, decide_eq_true (by omega)]
  · rw [decide_eq_false h, decide_eq_false (by omega)]

theorem mod_two_pow_add_byte (y b : Nat) :
    y % 2 ^ (8 * (b + 1)) = y % 2 ^ (8 * b) + 2 ^ (8 * b) * byteNat y b := by
  unfold byteNat
  rw [show 8 * (b + 1) = 8 * b + 8 by omega, Nat.pow_add, Nat.mod_mul, show (2 : Nat) ^ 8 = 256 from rfl]

/-- **`SIGNEXTEND`**: byte `b < 31` extends the low `8(b+1)` bits of `y` as a signed integer. -/
theorem sI_signextend (b y : U256) (hb : b.toNat < 31) :
    sI (U256.signextend b y) =
      if y.toNat % 2 ^ (8 * (b.toNat + 1)) < 2 ^ (8 * (b.toNat + 1) - 1)
      then ((y.toNat % 2 ^ (8 * (b.toNat + 1)) : Nat) : Int)
      else ((y.toNat % 2 ^ (8 * (b.toNat + 1)) : Nat) : Int) - 2 ^ (8 * (b.toNat + 1)) := by
  have hlt : b < 31 := by
    rw [U256.lt_iff_toNat_lt_toNat, show (31 : U256).toNat = 31 by decide]; exact hb
  unfold U256.signextend
  rw [dif_pos hlt]
  simp only [Bytes.pack_eq_self (U256.length_toBytes y)]
  have hz : (y.toBytes[32 - (b.toNat + 1)]'(by rw [U256.length_toBytes]; omega)).toNat =
      byteNat y.toNat b.toNat := by
    rw [← List.getD_eq_getElem (d := 0), U256.toBytes_getD y (by omega),
      show 31 - (32 - (b.toNat + 1)) = b.toNat by omega]
  generalize hn : 8 * (b.toNat + 1) = n
  have hn1 : n - 1 = 8 * b.toNat + 7 := by omega
  have hn2 : n ≤ 248 := by omega
  have hP : 2 ^ n = 256 * 2 ^ (8 * b.toNat) := by
    rw [← hn, show 8 * (b.toNat + 1) = 8 + 8 * b.toNat by omega, Nat.pow_add]
  have hP1 : 2 ^ (n - 1) = 128 * 2 ^ (8 * b.toNat) := by
    rw [hn1, show 8 * b.toNat + 7 = 7 + 8 * b.toNat by omega, Nat.pow_add]
  have hm := mod_two_pow_add_byte y.toNat b.toNat
  rw [hn] at hm
  have hr := Nat.mod_lt y.toNat (show 0 < 2 ^ (8 * b.toNat) by positivity)
  have hbyte : byteNat y.toNat b.toNat < 256 := Nat.mod_lt _ (by omega)
  have hbit : 128 ≤ byteNat y.toNat b.toNat ↔ 2 ^ (n - 1) ≤ y.toNat % 2 ^ n := by
    rw [hP1, hm]
    constructor
    · intro h
      exact Nat.le_add_left_of_le (Nat.mul_comm 128 _ ▸ Nat.mul_le_mul_left _ h)
    · intro h
      by_contra hc
      have : 2 ^ (8 * b.toNat) * byteNat y.toNat b.toNat ≤ 2 ^ (8 * b.toNat) * 127 :=
        Nat.mul_le_mul_left _ (by omega)
      omega
  have h248 : 2 ^ n ≤ 2 ^ 248 := Nat.pow_le_pow_right (by omega) hn2
  have hyn := Nat.mod_lt y.toNat (show 0 < 2 ^ n by positivity)
  rw [UInt8.highBit_iff, hz]
  by_cases hc : 128 ≤ byteNat y.toNat b.toNat
  · rw [decide_eq_true hc]
    have hge := hbit.mp hc
    rw [if_neg (by omega)]
    have hT : ((U256.max <<< n) ||| y).toNat = 2 ^ 256 - 2 ^ n + y.toNat % 2 ^ n := by
      rw [U256.toNat_or, U256.toNat_shiftLeft, U256.toNat_max]
      have e : 2 ^ 256 - 2 ^ n + y.toNat % 2 ^ n =
          ((2 ^ (256 - n) - 1) <<< n) ||| y.toNat % 2 ^ n := by
        rw [← Nat.shiftLeft_add_eq_or_of_lt hyn, Nat.shiftLeft_eq, Nat.sub_mul, Nat.one_mul,
          ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      rw [e]
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
      by_cases h1 : j < n
      · simp only [h1, decide_true, Bool.true_and, ge_iff_le, show ¬ (n ≤ j) by omega,
          decide_false, Bool.false_and, Bool.false_or, Bool.and_false]
      · by_cases h2 : j < 256
        · simp only [h1, h2, decide_true, decide_false, Bool.true_and, Bool.false_and, ge_iff_le,
            show n ≤ j by omega, show j - n < 256 - n by omega, show j - n < 256 by omega,
            Bool.or_false, Bool.true_or]
        · rw [testBit_toNat_ge y (by omega)]
          simp only [h1, h2, decide_false, Bool.false_and, ge_iff_le, show n ≤ j by omega,
            show ¬ (j - n < 256 - n) by omega, Bool.and_false, Bool.or_false]
    simp only [Bool.cond_true]
    rw [sI_eq, hT, if_neg (by omega)]
    have hcast : (((2 : Nat) ^ n : Nat) : Int) = (2 : Int) ^ n := by push_cast; rfl
    omega
  · rw [decide_eq_false hc]
    have hlt' : y.toNat % 2 ^ n < 2 ^ (n - 1) := by
      by_contra h; exact hc (hbit.mpr (by omega))
    rw [if_pos hlt']
    simp only [Bool.cond_false]
    rw [sI_eq, U256.toNat_and, U256.toNat_shiftRight, U256.toNat_max,
      two_pow_sub_one_shiftRight (by omega), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod,
      if_pos (by omega)]

/-! ### The lowest set bit: `x & (0 - x)` -/

/-- **`and(x, sub(0, x))` isolates the lowest set bit of `x`.** -/
theorem toNat_and_zero_sub {x : U256} {k : Nat} (hk256 : k < 256) (hk : x.toNat.testBit k = true)
    (hlow : ∀ j < k, x.toNat.testBit j = false) : (x &&& (0 - x)).toNat = 2 ^ k := by
  have he : encode (x &&& (0 - x)) = BitVec.twoPow 256 k := by
    rw [show x &&& (0 - x) = U256.and x (0 - x) from rfl, encode_and, encode_sub, encode_zero,
      show (0 : BitVec 256) - encode x = -encode x from BitVec.zero_sub _]
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_neg, BitVec.getLsbD_twoPow, getLsbD_encode]
    simp only [hi, decide_true, Bool.true_and, hk256]
    by_cases hik : i = k
    · subst hik
      rw [hk]
      have : ¬ ∃ j < i, (encode x).getLsbD j = true := by
        rintro ⟨j, hj, hj'⟩
        rw [getLsbD_encode, hlow j hj, Bool.and_false] at hj'
        exact Bool.false_ne_true hj'
      simp only [this, decide_false, decide_true, Bool.true_xor, Bool.not_false, Bool.and_self]
    · rw [decide_eq_false (Ne.symm hik)]
      by_cases hik' : i < k
      · rw [hlow i hik', Bool.false_and]
      · have : ∃ j < i, (encode x).getLsbD j = true :=
          ⟨k, by omega, by rw [getLsbD_encode, hk, decide_eq_true hk256, Bool.true_and]⟩
        simp only [this, decide_true, Bool.xor_true, Bool.and_not_self]
  rw [← encode_toNat, he, BitVec.toNat_twoPow, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by omega) hk256)]

/-! ### Signed readings of `+`, `-`, `*`, and of `SIGNEXTEND` as a balanced remainder -/

theorem sI_add (x y : U256) : sI (x + y) = (sI x + sI y).bmod (2 ^ 256) := by
  unfold sI; rw [encode_add, BitVec.toInt_add]

theorem sI_sub (x y : U256) : sI (x - y) = (sI x - sI y).bmod (2 ^ 256) := by
  unfold sI; rw [encode_sub, BitVec.toInt_sub]

theorem sI_mul (x y : U256) : sI (x * y) = (sI x * sI y).bmod (2 ^ 256) := by
  unfold sI; rw [encode_mul, BitVec.toInt_mul]

/-- A word's number and its signed reading agree modulo any `2 ^ k`, `k ≤ 256`. -/
theorem toNat_emod_eq_sI_emod (x : U256) {k : Nat} (hk : k ≤ 256) :
    (x.toNat : Int) % 2 ^ k = sI x % 2 ^ k := by
  rw [sI_eq]
  split
  · rfl
  · have hd : (2 : Int) ^ k ∣ 2 ^ 256 := pow_dvd_pow 2 hk
    obtain ⟨q, hq⟩ := hd
    rw [hq, Int.sub_eq_add_neg, ← Int.mul_neg, Int.add_mul_emod_self_left]

/-- **`SIGNEXTEND` byte `b < 31` is the balanced remainder modulo `2 ^ (8(b+1))`.** -/
theorem sI_signextend_bmod (b y : U256) (hb : b.toNat < 31) :
    sI (U256.signextend b y) = (sI y).bmod (2 ^ (8 * (b.toNat + 1))) := by
  have key : sI y % ((2 ^ (8 * (b.toNat + 1)) : Nat) : Int) =
      (y.toNat : Int) % ((2 ^ (8 * (b.toNat + 1)) : Nat) : Int) := by
    push_cast; exact (toNat_emod_eq_sI_emod y (by omega)).symm
  rw [sI_signextend b y hb, ← Int.emod_bmod, key, Int.emod_bmod, Int.bmod_def]
  generalize hn : 8 * (b.toNat + 1) = n
  have hn1 : 1 ≤ n := by omega
  have hh : (((2 ^ n : Nat) : Int) + 1) / 2 = 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_succ]
    push_cast
    omega
  rw [hh]
  have hcast : (((y.toNat % 2 ^ n : Nat)) : Int) = (y.toNat : Int) % ((2 ^ n : Nat) : Int) := by
    push_cast; rfl
  rw [← hcast]
  by_cases h : y.toNat % 2 ^ n < 2 ^ (n - 1)
  · rw [if_pos h, if_pos (by exact_mod_cast h)]
  · rw [if_neg h, if_neg (by exact_mod_cast h)]
    push_cast; rfl

/-- `AND` with the mask of the low `k` bits is the remainder modulo `2 ^ k`. -/
theorem toNat_and_lowMask (x : U256) {k : Nat} (hk : k ≤ 256) :
    (x &&& Nat.toU256 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [U256.toNat_and, U256.toNat_toU256_of_lt (by
    have : 2 ^ k ≤ 2 ^ 256 := Nat.pow_le_pow_right (by omega) hk
    omega), Nat.and_two_pow_sub_one_eq_mod]

end Blanc.Lift.WordBits
