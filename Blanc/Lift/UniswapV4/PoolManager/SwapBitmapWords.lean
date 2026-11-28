import Blanc.Lift.UniswapV4.PoolManager.SwapCallees
import Blanc.Lift.WordSigned
import Blanc.CL.TickBitmap

/-!
# Slice 3 (`swap`): the words of the bitmap search, read as `Blanc/CL`'s integers

The word computations the inlined `TickBitmap.nextInitializedTickWithinOneWord` performs
(`c89`), each read as the integer specification `Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord`
states: the compressed tick, the word and bit positions, the two masks, Solady's `ffs` de Bruijn
lookup (`ffsBytes`), and the returned tick's `int24` arithmetic.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Lift.WordBits Jaune.WordRepresentation

/-! ### `wrapI` is the balanced remainder -/

theorem wrapI_eq_bmod {n : Nat} (hn : 0 < n) (x : Int) :
    Blanc.CL.wrapI n x = x.bmod (2 ^ n) := by
  unfold Blanc.CL.wrapI
  rw [Int.bmod_def]
  have hh : (((2 ^ n : Nat) : Int) + 1) / 2 = 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel, Nat.pow_succ]
    push_cast
    omega
  rw [hh]
  push_cast
  rfl

/-- The balanced remainder of a word's number is that of its signed reading. -/
theorem bmod_toNat_eq (x : U256) {k : Nat} (hk : k ≤ 256) :
    (x.toNat : Int).bmod (2 ^ k) = (x.toInt).bmod (2 ^ k) := by
  rw [← Int.emod_bmod, ← Int.emod_bmod (x.toInt)]
  congr 1
  push_cast
  exact toNat_emod_eq_toInt_emod x hk

/-- `SIGNEXTEND 2` (`int24`). -/
theorem toInt_sx2 (w : U256) : (U256.signextend (Bytes.toU256 [2]) w).toInt = (w.toInt).bmod (2 ^ 24) := by
  rw [U256.toInt_signextend, show (Bytes.toU256 [2]).toNat = 2 by decide]
  exact bmod_toNat_eq w (by decide)

/-- `SIGNEXTEND 1` (`int16`). -/
theorem toInt_sx1 (w : U256) : (U256.signextend (Bytes.toU256 [1]) w).toInt = (w.toInt).bmod (2 ^ 16) := by
  rw [U256.toInt_signextend, show (Bytes.toU256 [1]).toNat = 1 by decide]
  exact bmod_toNat_eq w (by decide)

/-- The `int24` a word holds in its low 24 bits. -/
theorem toInt_sx2_eq_wrapI (w : U256) :
    (U256.signextend (Bytes.toU256 [2]) w).toInt = Blanc.CL.wrapI 24 w.toNat := by
  rw [toInt_sx2, wrapI_eq_bmod (by decide), bmod_toNat_eq w (by decide)]

theorem toInt_zero : (Bytes.toU256 []).toInt = 0 := by decide

theorem toInt_one : (Bytes.toU256 [1]).toInt = 1 := by decide

theorem bmod_eq_self {x : Int} {k : Nat} (hk : 0 < k) (h1 : -2 ^ (k - 1) ≤ x) (h2 : x < 2 ^ (k - 1)) :
    x.bmod (2 ^ k) = x := by
  apply Int.bmod_eq_of_le
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h1
    push_cast [Nat.pow_succ]
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel] at h2
    push_cast [Nat.pow_succ]
    omega

/-- A word built from an integer: `decode` of its 256-bit two's complement. -/
def wordOfInt (z : Int) : U256 := decode (BitVec.ofInt 256 z)

theorem toInt_wordOfInt (z : Int) : (wordOfInt z).toInt = z.bmod (2 ^ 256) := by
  rw [toInt_eq_encode]
  unfold wordOfInt
  rw [encode_decode, BitVec.toInt_ofInt]

theorem eq_wordOfInt {x : U256} {z : Int} (h : x.toInt = z) : x = wordOfInt z := by
  apply U256.toInt_inj
  rw [toInt_wordOfInt, ← h]
  have h1 := U256.le_toInt x
  have h2 := U256.toInt_lt x
  exact (bmod_eq_self (k := 256) (by decide) (by norm_num only; exact h1) (by norm_num only; exact h2)).symm

/-! ### The compressed tick -/

theorem toInt_ite01 (b : Prop) [Decidable b] :
    (if b then (1 : U256) else 0).toInt = if b then 1 else 0 := by
  split <;> decide

/-- **`compress`**: `sub(sdiv(t, s), slt(smod(t, s), 0))` on `int24` words with a positive spacing
is `Blanc.CL.TickBitmap.compress`, and it is again an `int24`. -/
theorem toInt_compress {T S : U256} (ht1 : -2 ^ 23 ≤ T.toInt) (ht2 : T.toInt < 2 ^ 23) (hs1 : 0 < S.toInt)
    (hs2 : S.toInt < 2 ^ 23) :
    (T.sdiv S - (T.smod S).sltCheck (Bytes.toU256 [])).toInt =
        Blanc.CL.TickBitmap.compress (T.toInt) (S.toInt) ∧
      -2 ^ 23 ≤ Blanc.CL.TickBitmap.compress (T.toInt) (S.toInt) ∧
      Blanc.CL.TickBitmap.compress (T.toInt) (S.toInt) < 2 ^ 23 := by
  generalize ht : T.toInt = t at *
  generalize hsp : S.toInt = sp at *
  have hsp0 : sp ≠ 0 := by omega
  have hfl := Blanc.CL.TickBitmap.compress_of_pos t hs1
  have e1 := Int.ediv_mul_le t (show sp ≠ 0 from hsp0)
  have e2 := Int.lt_ediv_add_one_mul_self t hs1
  have hq1 : -2 ^ 23 ≤ t / sp := by
    by_contra h
    have : t / sp ≤ -2 ^ 23 - 1 := by omega
    nlinarith
  have hq2 : t / sp < 2 ^ 23 := by
    by_contra h
    have : 2 ^ 23 ≤ t / sp := by omega
    nlinarith
  have hdef := hfl
  unfold Blanc.CL.TickBitmap.compress Blanc.CL.evmSDiv Blanc.CL.evmSMod at hdef
  rw [if_neg hsp0, if_neg hsp0] at hdef
  refine ⟨?_, by omega, by omega⟩
  unfold Blanc.CL.TickBitmap.compress Blanc.CL.evmSDiv Blanc.CL.evmSMod
  rw [if_neg hsp0, if_neg hsp0, U256.toInt_sub, U256.toInt_sdiv, sltCheck_eq, toInt_ite01, U256.toInt_smod, toInt_zero, ht, hsp,
    if_neg (show ¬ (t = -2 ^ 255 ∧ sp = -1) by omega), if_neg hsp0]
  have htd : -2 ^ 23 ≤ t.tdiv sp ∧ t.tdiv sp ≤ 2 ^ 23 := by
    split at hdef <;> omega
  apply bmod_eq_self (k := 256) (by decide)
  · split <;> norm_num only <;> omega
  · split <;> norm_num only <;> omega

/-! ### Word and bit positions, and the two masks -/

theorem bmod24_bounds (x : Int) : -2 ^ 23 ≤ x.bmod (2 ^ 24) ∧ x.bmod (2 ^ 24) < 2 ^ 23 := by
  have h1 := Int.le_bmod (x := x) (m := 2 ^ 24) (by decide)
  have h2 := Int.bmod_lt (x := x) (m := 2 ^ 24) (by decide)
  norm_num only at h1 h2 ⊢
  omega

/-- `int16(sar(8, int24(compressed)))`: the word position. -/
theorem toInt_wordPos (C : U256) :
    (U256.signextend (Bytes.toU256 [1])
      ((U256.signextend (Bytes.toU256 [2]) C).arithmeticShiftRight (Bytes.toU256 [8]).toNat)).toInt =
      (C.toInt).bmod (2 ^ 24) >>> 8 := by
  rw [toInt_sx1, U256.toInt_arithmeticShiftRight, toInt_sx2, show (Bytes.toU256 [8]).toNat = 8 by decide, Int.shiftRight_eq_div_pow]
  have := bmod24_bounds (C.toInt)
  norm_num only at this
  apply bmod_eq_self (k := 16) (by decide) <;> norm_num only <;> omega

/-- `uint8(compressed)`: the bit position. -/
theorem toNat_bitPos (C : U256) : (U256.and C (Bytes.toU256 [255])).toNat = (C.toInt % 256).toNat := by
  rw [show U256.and C (Bytes.toU256 [255]) = C &&& Nat.toU256 (2 ^ 8 - 1) by rfl,
    toNat_and_lowMask C (by decide)]
  have := toNat_emod_eq_toInt_emod C (k := 8) (by decide)
  norm_num only at this
  omega

theorem toNat_255_sub {b : U256} (hb : b.toNat < 256) :
    (Bytes.toU256 [255] - b).toNat = 255 - b.toNat := by
  rw [← encode_toNat, encode_sub, BitVec.toNat_sub, encode_toNat, encode_toNat,
    show (Bytes.toU256 [255]).toNat = 255 by decide]
  omega

/-- The mask of the search at or below: `type(uint256).max >> (255 - bitPos)`. -/
theorem toNat_lteMask {b : U256} (hb : b.toNat < 256) :
    (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] >>> (Bytes.toU256 [255] - b).toNat).toNat = 2 ^ (b.toNat + 1) - 1 := by
  rw [show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] : U256) = U256.max by decide, toNat_255_sub hb,
    show 255 - b.toNat = 256 - (b.toNat + 1) by omega]
  exact U256.toNat_max_shiftRight (by omega)

/-- The mask of the search above: `~((1 << bitPos) - 1)`, written `not(add(shl(bitPos, 1), max))`. -/
theorem toNat_gtMask {b : U256} (hb : b.toNat < 256) :
    (~~~(Bytes.toU256 [1] <<< b.toNat + Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255])).toNat = 2 ^ 256 - 2 ^ b.toNat := by
  rw [U256.toNat_complement, U256.toNat_add, U256.toNat_shiftLeft, show (Bytes.toU256 [1]).toNat = 1 by decide,
    show (Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255] : U256).toNat = 2 ^ 256 - 1 by decide, Nat.one_shiftLeft]
  unfold Nat.lowBits
  have h1 : 1 ≤ 2 ^ b.toNat := Nat.one_le_two_pow
  have h2 : 2 ^ b.toNat < 2 ^ 256 := Nat.pow_lt_pow_right (by omega) hb
  rw [Nat.mod_eq_of_lt h2]
  have : (2 ^ b.toNat + (2 ^ 256 - 1)) % 2 ^ 256 = 2 ^ b.toNat - 1 := by omega
  rw [this]
  omega

/-! ### Solady's `ffs` (least significant bit) as the bytecode computes it -/

/-- The high part of `LibBit.ffs`'s result: a de Bruijn lookup of the isolated bit `X`. -/
def ffsR (X : U256) : U256 :=
  U256.and ((Bytes.toU256 [128, 64, 64, 85, 67, 0, 82, 102, 68, 50, 0, 0, 80, 32, 97, 6, 116, 5, 48, 38, 2, 0, 0, 16, 117, 6, 32, 1, 118, 17, 112, 119] <<<
      (U256.and ((X * Bytes.toU256 [182, 219, 109, 182, 221, 221, 221, 221, 211, 77, 52, 211, 73, 36, 146, 73, 33, 8, 66, 16, 140, 99, 24, 198, 57, 206, 115, 156, 255, 255, 255, 255]) >>> (Bytes.toU256 [248]).toNat)
        (Bytes.toU256 [252])).toNat) >>> (Bytes.toU256 [247]).toNat) (Bytes.toU256 [1, 224])

/-- `LibBit.ffs` on the isolated lowest bit `X` of a word, in the bytecode's operation order. -/
def ffsBytes (X : U256) : U256 :=
  U256.or (UInt8.toU256 (List.getD (Bytes.toU256 [31, 13, 30, 16, 12, 29, 7, 15, 9, 11, 25, 19, 28, 23, 6, 1, 14, 17, 8, 10, 26, 20, 24, 2, 18, 27, 21, 3, 22, 4, 5]).toBytes
      (U256.and (Bytes.toU256 [215, 100, 83, 224] / (X >>> (ffsR X).toNat)) (Bytes.toU256 [31])).toNat 0))
    (ffsR X)

/-- **`ffs` on the bytes**: on the isolated bit `2 ^ k` it returns `k`, for every `k < 256`. -/
theorem ffsBytes_two_pow : ∀ k, k < 256 → (ffsBytes (Nat.toU256 (2 ^ k))).toNat = k := by
  decide +kernel

/-- **The least significant bit on the bytes**: `ffs(and(sub(0, m), m))` is `Blanc/CL`'s `lsb`. -/
theorem ffsBytes_lsb {M : U256} (hM : M ≠ 0) :
    (ffsBytes (U256.and (Bytes.toU256 [] - M) M)).toNat = Blanc.CL.BitMath.lsb M.toNat := by
  have hM0 : M.toNat ≠ 0 := fun h => hM (U256.toNat_inj M 0 (by rw [h]; rfl))
  obtain ⟨hk1, hk2, hk3⟩ := Blanc.CL.lsbGo_spec 256 M.toNat hM0 (U256.toNat_lt M)
  have hX : U256.and (Bytes.toU256 [] - M) M = Nat.toU256 (2 ^ Blanc.CL.BitMath.lsbGo 256 M.toNat) := by
    apply U256.toNat_inj
    rw [show U256.and (Bytes.toU256 [] - M) M = (Bytes.toU256 [] - M) &&& M from rfl,
      U256.and_comm, show (Bytes.toU256 [] : U256) = 0 by decide,
      toNat_and_zero_sub hk1 hk2 hk3, U256.toNat_toU256_of_lt (Nat.pow_lt_pow_right (by omega) hk1)]
  rw [hX, ffsBytes_two_pow _ hk1]
  rfl

/-! ### The returned tick's `int24` arithmetic -/

theorem dvd_two_pow_256 {k : Nat} (hk : k ≤ 256) : (2 ^ k : Nat) ∣ 2 ^ 256 := pow_dvd_pow 2 hk

/-- `int24(int24(a) * s)`. -/
theorem toInt_tickOut (A S : U256) :
    (U256.signextend (Bytes.toU256 [2]) (U256.signextend (Bytes.toU256 [2]) A * S)).toInt =
      ((A.toInt).bmod (2 ^ 24) * S.toInt).bmod (2 ^ 24) := by
  rw [toInt_sx2, U256.toInt_mul, toInt_sx2, Int.bmod_bmod_of_dvd (dvd_two_pow_256 (by decide))]

theorem toInt_sub_bmod24 (A B : U256) : ((A - B).toInt).bmod (2 ^ 24) = (A.toInt - B.toInt).bmod (2 ^ 24) := by
  rw [U256.toInt_sub, Int.bmod_bmod_of_dvd (dvd_two_pow_256 (by decide))]

theorem toInt_add_bmod24 (A B : U256) : ((A + B).toInt).bmod (2 ^ 24) = (A.toInt + B.toInt).bmod (2 ^ 24) := by
  rw [U256.toInt_add, Int.bmod_bmod_of_dvd (dvd_two_pow_256 (by decide))]

theorem toInt_of_toNat_lt {D : U256} (h : D.toNat < 2 ^ 255) : D.toInt = D.toNat := by
  unfold U256.toInt
  rw [if_pos h]

/-- `int24(d)` of a small unsigned word is the word. -/
theorem toInt_sx2_small {D : U256} (h : D.toNat < 2 ^ 23) :
    (U256.signextend (Bytes.toU256 [2]) D).toInt = D.toNat := by
  rw [toInt_sx2, toInt_of_toNat_lt (by omega)]
  apply bmod_eq_self (k := 24) (by decide) <;> norm_num only <;> omega

theorem toNat_sub_of_le {x y : U256} (h : y.toNat ≤ x.toNat) : (x - y).toNat = x.toNat - y.toNat := by
  rw [← encode_toNat, encode_sub, BitVec.toNat_sub, encode_toNat, encode_toNat]
  have := U256.toNat_lt x
  omega

theorem toNat_and255 (x : U256) : (U256.and x (Bytes.toU256 [255])).toNat = x.toNat % 256 := by
  rw [show U256.and x (Bytes.toU256 [255]) = x &&& Nat.toU256 (2 ^ 8 - 1) by rfl,
    toNat_and_lowMask x (by decide)]
  rfl

/-- `uint8(bitPos - r)`, when `r ≤ bitPos`. -/
theorem toInt_offset {b r : U256} (hb : b.toNat < 256) (hr : r.toNat ≤ b.toNat) :
    (U256.signextend (Bytes.toU256 [2]) (U256.and (b - r) (Bytes.toU256 [255]))).toInt =
      ((b.toNat - r.toNat : Nat) : Int) := by
  have h1 : (U256.and (b - r) (Bytes.toU256 [255])).toNat = b.toNat - r.toNat := by
    rw [toNat_and255, toNat_sub_of_le hr]; omega
  rw [toInt_sx2_small (by omega), h1]

/-! ### The four paths of the search against `Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord` -/

/-- The all-ones word. -/
abbrev ffW : U256 := Bytes.toU256 [255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255, 255]

theorem toNat_bitPos_lt (C : U256) : (U256.and C (Bytes.toU256 [255])).toNat < 256 := by
  rw [toNat_and255]; omega

theorem lteMasked_toNat (V C : U256) :
    (U256.and V (ffW >>> (Bytes.toU256 [255] - U256.and C (Bytes.toU256 [255])).toNat)).toNat =
      V.toNat &&& (2 ^ ((C.toInt % 256).toNat + 1) - 1) := by
  rw [U256.toNat_and V, toNat_lteMask (toNat_bitPos_lt C), toNat_bitPos]

/-- **Searching at or below, a set bit found.** -/
theorem lte_found {C S V r : U256} (bm : Int → Nat) {t sp : Int}
    (hC : C.toInt = Blanc.CL.TickBitmap.compress t sp) (hS : S.toInt = sp)
    (hV : V.toNat = bm (Blanc.CL.TickBitmap.compress t sp >>> 8))
    (hM : (U256.and V (ffW >>> (Bytes.toU256 [255] - U256.and C (Bytes.toU256 [255])).toNat)) ≠ 0)
    (hr : r.toNat = Nat.log2
      (U256.and V (ffW >>> (Bytes.toU256 [255] - U256.and C (Bytes.toU256 [255])).toNat)).toNat) :
    (U256.signextend (Bytes.toU256 [2]) (U256.signextend (Bytes.toU256 [2])
        (C - U256.signextend (Bytes.toU256 [2])
          (U256.and (U256.and C (Bytes.toU256 [255]) - r) (Bytes.toU256 [255]))) * S)).toInt =
      (Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord bm t sp true).1 ∧
    (Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord bm t sp true).2 = true := by
  unfold Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord Blanc.CL.TickBitmap.position
    Blanc.CL.BitMath.msb
  simp only [ite_true]
  have hMn := lteMasked_toNat V C
  have hM0 : (U256.and V (ffW >>> (Bytes.toU256 [255] - U256.and C (Bytes.toU256 [255])).toNat)).toNat ≠ 0 :=
    fun h => hM (U256.toNat_inj _ 0 (by rw [h]; rfl))
  have hbp := toNat_bitPos C
  rw [hC] at hMn hbp
  rw [hV] at hMn
  rw [hMn] at hr hM0
  rw [toInt_tickOut, toInt_sub_bmod24]
  generalize Blanc.CL.TickBitmap.compress t sp = c at *
  generalize (c % 256).toNat = bp at *
  have hlog : Nat.log2 (bm (c >>> 8) &&& (2 ^ (bp + 1) - 1)) ≤ bp := by
    have h2 : 0 < 2 ^ (bp + 1) := Nat.two_pow_pos _
    have hlt : bm (c >>> 8) &&& (2 ^ (bp + 1) - 1) < 2 ^ (bp + 1) :=
      lt_of_le_of_lt Nat.and_le_right (by omega)
    have := (Nat.log2_lt hM0).mpr hlt
    omega
  rw [toInt_offset (toNat_bitPos_lt C) (by rw [hr, hbp]; exact hlog), hC, hS, hbp, hr,
    wrapI_eq_bmod (by decide), wrapI_eq_bmod (by decide)]
  simp only [bne_iff_ne, ne_eq, hM0, not_false_eq_true, decide_true, ite_true, and_true]

/-- **Searching at or below, the word empty below the bit**: the search stops at the word's
lowest tick, uninitialised. -/
theorem lte_empty {C S V : U256} (bm : Int → Nat) {t sp : Int}
    (hC : C.toInt = Blanc.CL.TickBitmap.compress t sp) (hS : S.toInt = sp)
    (hV : V.toNat = bm (Blanc.CL.TickBitmap.compress t sp >>> 8))
    (hM : (U256.and V (ffW >>> (Bytes.toU256 [255] - U256.and C (Bytes.toU256 [255])).toNat)) = 0) :
    (U256.signextend (Bytes.toU256 [2]) (U256.signextend (Bytes.toU256 [2])
        (C - U256.signextend (Bytes.toU256 [2]) (U256.and C (Bytes.toU256 [255]))) * S)).toInt =
      (Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord bm t sp true).1 ∧
    (Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord bm t sp true).2 = false := by
  unfold Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord Blanc.CL.TickBitmap.position
  simp only [ite_true]
  have hMn := lteMasked_toNat V C
  rw [hM] at hMn
  have hbp := toNat_bitPos C
  rw [hC] at hMn hbp
  rw [hV] at hMn
  rw [← hMn]
  rw [toInt_tickOut, toInt_sub_bmod24, toInt_sx2_small (by rw [hbp]; omega), hC, hS, hbp,
    wrapI_eq_bmod (by decide), wrapI_eq_bmod (by decide)]
  simp only [show (U256.toNat 0) = 0 from rfl, bne_self_eq_false, Bool.false_eq_true, ite_false,
    and_self]

theorem gtMasked_toNat (V C1 : U256) :
    (U256.and V (~~~(Bytes.toU256 [1] <<< (U256.and C1 (Bytes.toU256 [255])).toNat + ffW))).toNat =
      V.toNat &&& (2 ^ 256 - 2 ^ (C1.toInt % 256).toNat) := by
  rw [U256.toNat_and V, toNat_gtMask (toNat_bitPos_lt C1), toNat_bitPos]

/-- The compressed tick plus one, as a word and as `Blanc/CL`'s `int24` `wrapI 24 (c + 1)`. -/
theorem gt_prefix {C : U256} {c : Int} (hC : C.toInt = c) (h1 : -2 ^ 23 ≤ c) (h2 : c < 2 ^ 23) :
    (C + Bytes.toU256 [1]).toInt = c + 1 ∧
    (U256.signextend (Bytes.toU256 [2]) (C + Bytes.toU256 [1])).toInt = Blanc.CL.wrapI 24 (c + 1) ∧
    ((C + Bytes.toU256 [1]).toInt % 256).toNat = (Blanc.CL.wrapI 24 (c + 1) % 256).toNat ∧
    ((C + Bytes.toU256 [1]).toInt).bmod (2 ^ 24) = Blanc.CL.wrapI 24 (c + 1) := by
  have e1 : (C + Bytes.toU256 [1]).toInt = c + 1 := by
    rw [U256.toInt_add, hC, toInt_one]
    apply bmod_eq_self (k := 256) (by decide) <;> norm_num only <;> omega
  have e2 : ((C + Bytes.toU256 [1]).toInt).bmod (2 ^ 24) = Blanc.CL.wrapI 24 (c + 1) := by
    rw [e1, wrapI_eq_bmod (by decide)]
  refine ⟨e1, by rw [toInt_sx2, e2], ?_, e2⟩
  rw [← e2, e1]
  congr 1
  have := Int.bmod_emod (x := c + 1) (m := 2 ^ 24)
  have hd : (256 : Int) ∣ ((2 ^ 24 : Nat) : Int) := ⟨65536, by norm_num only⟩
  rw [← Int.emod_emod_of_dvd ((c + 1).bmod (2 ^ 24)) hd, this, Int.emod_emod_of_dvd _ hd]

theorem and255_comm (x : U256) : U256.and (Bytes.toU256 [255]) x = U256.and x (Bytes.toU256 [255]) :=
  U256.and_comm (Bytes.toU256 [255]) x

/-- **Searching above, a set bit found.** -/
theorem gt_found {C S V : U256} (bm : Int → Nat) {t sp : Int}
    (hC : C.toInt = Blanc.CL.TickBitmap.compress t sp)
    (h1 : -2 ^ 23 ≤ Blanc.CL.TickBitmap.compress t sp) (h2 : Blanc.CL.TickBitmap.compress t sp < 2 ^ 23)
    (hS : S.toInt = sp)
    (hV : V.toNat = bm (Blanc.CL.wrapI 24 (Blanc.CL.TickBitmap.compress t sp + 1) >>> 8))
    (hM : (U256.and V (~~~(Bytes.toU256 [1] <<< (U256.and (C + Bytes.toU256 [1]) (Bytes.toU256 [255])).toNat + ffW))) ≠ 0) :
    (U256.signextend (Bytes.toU256 [2]) (U256.signextend (Bytes.toU256 [2])
        (U256.signextend (Bytes.toU256 [2]) (C + Bytes.toU256 [1]) +
          U256.signextend (Bytes.toU256 [2])
            (U256.and (ffsBytes (U256.and (Bytes.toU256 [] - (U256.and V (~~~(Bytes.toU256 [1] <<< (U256.and (C + Bytes.toU256 [1]) (Bytes.toU256 [255])).toNat + ffW)))) (U256.and V (~~~(Bytes.toU256 [1] <<< (U256.and (C + Bytes.toU256 [1]) (Bytes.toU256 [255])).toNat + ffW)))) -
              U256.and (Bytes.toU256 [255]) (C + Bytes.toU256 [1])) (Bytes.toU256 [255]))) * S)).toInt =
      (Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord bm t sp false).1 ∧
    (Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord bm t sp false).2 = true := by
  unfold Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord Blanc.CL.TickBitmap.position
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨e1, e2, e3, e4⟩ := gt_prefix hC h1 h2
  have hMn := gtMasked_toNat V (C + Bytes.toU256 [1])
  rw [e3, hV] at hMn
  have hbp := toNat_bitPos (C + Bytes.toU256 [1])
  rw [e3] at hbp
  have hffs := ffsBytes_lsb hM
  rw [hMn] at hffs
  have hM0 : (U256.and V (~~~(Bytes.toU256 [1] <<< (U256.and (C + Bytes.toU256 [1]) (Bytes.toU256 [255])).toNat + ffW))).toNat ≠ 0 := fun h => hM (U256.toNat_inj _ 0 (by rw [h]; rfl))
  rw [hMn] at hM0
  rw [and255_comm, toInt_tickOut, toInt_add_bmod24, e2, hS]
  generalize Blanc.CL.wrapI 24 (Blanc.CL.TickBitmap.compress t sp + 1) = c at *
  generalize (c % 256).toNat = bp at *
  have hbp256 : bp < 256 := by rw [← hbp]; exact toNat_bitPos_lt _
  have hlt : bm (c >>> 8) &&& (2 ^ 256 - 2 ^ bp) < 2 ^ 256 :=
    lt_of_le_of_lt Nat.and_le_right (by have := Nat.two_pow_pos bp; omega)
  obtain ⟨hl1, hl2, -⟩ := Blanc.CL.lsbGo_spec 256 _ hM0 hlt
  have hl3 : bp ≤ Blanc.CL.BitMath.lsbGo 256 (bm (c >>> 8) &&& (2 ^ 256 - 2 ^ bp)) := by
    rw [Nat.testBit_and, Blanc.CL.mask_gt_testBit (by omega)] at hl2
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp hl2).2).1
  rw [toInt_offset (by rw [hffs]; exact hl1) (by rw [hffs, hbp]; exact hl3), hffs, hbp,
    wrapI_eq_bmod (by decide), wrapI_eq_bmod (by decide)]
  simp only [bne_iff_ne, ne_eq, hM0, not_false_eq_true, decide_true, ite_true, and_true]

/-- **Searching above, the word empty above the bit**: the search stops at the word's highest
tick, uninitialised. -/
theorem gt_empty {C S V : U256} (bm : Int → Nat) {t sp : Int}
    (hC : C.toInt = Blanc.CL.TickBitmap.compress t sp)
    (h1 : -2 ^ 23 ≤ Blanc.CL.TickBitmap.compress t sp) (h2 : Blanc.CL.TickBitmap.compress t sp < 2 ^ 23)
    (hS : S.toInt = sp)
    (hV : V.toNat = bm (Blanc.CL.wrapI 24 (Blanc.CL.TickBitmap.compress t sp + 1) >>> 8))
    (hM : (U256.and V (~~~(Bytes.toU256 [1] <<< (U256.and (C + Bytes.toU256 [1]) (Bytes.toU256 [255])).toNat + ffW))) = 0) :
    (U256.signextend (Bytes.toU256 [2]) (U256.signextend (Bytes.toU256 [2])
        (U256.signextend (Bytes.toU256 [2]) (C + Bytes.toU256 [1]) +
          U256.signextend (Bytes.toU256 [2])
            (U256.and (Bytes.toU256 [255] - U256.and (Bytes.toU256 [255]) (C + Bytes.toU256 [1]))
              (Bytes.toU256 [255]))) * S)).toInt =
      (Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord bm t sp false).1 ∧
    (Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord bm t sp false).2 = false := by
  unfold Blanc.CL.TickBitmap.nextInitializedTickWithinOneWord Blanc.CL.TickBitmap.position
  simp only [Bool.false_eq_true, ite_false]
  obtain ⟨e1, e2, e3, e4⟩ := gt_prefix hC h1 h2
  have hMn := gtMasked_toNat V (C + Bytes.toU256 [1])
  rw [hM, e3, hV] at hMn
  have hbp := toNat_bitPos (C + Bytes.toU256 [1])
  rw [e3] at hbp
  rw [← hMn, and255_comm, toInt_tickOut, toInt_add_bmod24, e2, hS,
    toInt_offset (b := Bytes.toU256 [255]) (by decide) (by rw [hbp, show (Bytes.toU256 [255]).toNat = 255 by decide]; omega),
    hbp, show (Bytes.toU256 [255]).toNat = 255 by decide, wrapI_eq_bmod (by decide), wrapI_eq_bmod (by decide)]
  simp only [show (U256.toNat 0) = 0 from rfl, bne_self_eq_false, Bool.false_eq_true, ite_false,
    and_self]
  refine ⟨?_, trivial⟩
  rw [wrapI_eq_bmod (by decide)]

/-! ### Scratch memory and flags -/

theorem scratch_pair_bytes {m1 m2 m3 : Memory} {a b : U256}
    (h2 : m2.ByteEq (m1.write (Bytes.toU256 []).toNat a.toBytes))
    (h3 : m3.ByteEq (m2.write (Bytes.toU256 [32]).toNat b.toBytes)) :
    (m3.read (Bytes.toU256 []).toNat (Bytes.toU256 [64]).toNat).1 = a.toBytes ++ b.toBytes := by
  rw [show (Bytes.toU256 []).toNat = 0 by decide, show (Bytes.toU256 [64]).toNat = 64 by decide]
  rw [show (Bytes.toU256 []).toNat = 0 by decide] at h2
  rw [show (Bytes.toU256 [32]).toNat = 32 by decide] at h3
  apply Memory.read_two_words_eq m3 0
  · rw [Memory.wordAt_eq_of_byteEq h3, Memory.wordAt_write_disjoint _ _ _ _
      (by rw [U256.length_toBytes]; omega), Memory.wordAt_eq_of_byteEq h2, Memory.wordAt_write_self]
  · rw [Memory.wordAt_eq_of_byteEq h3, show (0 + 32 : Nat) = 32 from rfl, Memory.wordAt_write_self]

theorem keccak_scratch {m1 m2 m3 : Memory} {a b : U256}
    (h2 : m2.ByteEq (m1.write (Bytes.toU256 []).toNat a.toBytes))
    (h3 : m3.ByteEq (m2.write (Bytes.toU256 [32]).toNat b.toBytes)) :
    keccakBytes (m3.read (Bytes.toU256 []).toNat (Bytes.toU256 [64]).toNat).1 = keccakTwoWords a b := by
  exact congrArg keccakBytes (scratch_pair_bytes h2 h3)

theorem scratch_agree {X m1 m2 m3 : Memory} {a b : U256} (h1 : m1.ByteEq X)
    (h2 : m2.ByteEq (m1.write (Bytes.toU256 []).toNat a.toBytes))
    (h3 : m3.ByteEq (m2.write (Bytes.toU256 [32]).toNat b.toBytes)) :
    ∀ j, 0x40 ≤ j → m3.byteAt j = X.byteAt j := by
  intro j hj
  rw [show (Bytes.toU256 []).toNat = 0 by decide] at h2
  rw [show (Bytes.toU256 [32]).toNat = 32 by decide] at h3
  rw [h3 j, Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega), h2 j,
    Memory.byteAt_write_of_ge (by rw [U256.length_toBytes]; omega), h1 j]

theorem iszero_iszero (M : U256) : (M.eqCheck 0).eqCheck 0 = if M = 0 then 0 else 1 := by
  unfold U256.eqCheck
  by_cases h : M = 0
  · rw [if_pos h, if_pos h]; decide
  · rw [if_neg h, if_neg h]; decide

theorem eqCheck_zero_left (x : U256) : (Bytes.toU256 []).eqCheck x = if x = 0 then 1 else 0 := by
  unfold U256.eqCheck
  by_cases h : x = 0
  · subst h; decide
  · rw [if_neg (fun h' => h (by rw [← h']; decide)), if_neg h]

theorem flag_eq_zero (M : U256) : (Bytes.toU256 []).eqCheck ((M.eqCheck 0).eqCheck 0) = 0 ↔ M ≠ 0 := by
  rw [eqCheck_zero_left, iszero_iszero]
  by_cases h : M = 0
  · rw [if_pos h, if_pos rfl]; exact ⟨fun h' => absurd h' (by decide), fun h' => absurd h h'⟩
  · rw [if_neg h, if_neg (by decide)]; exact ⟨fun _ => h, fun _ => rfl⟩

theorem flag_ne_zero (M : U256) : (Bytes.toU256 []).eqCheck ((M.eqCheck 0).eqCheck 0) ≠ 0 ↔ M = 0 := by
  rw [Ne, flag_eq_zero, not_not]

end Blanc.Lift.UniswapV4.PoolManager
