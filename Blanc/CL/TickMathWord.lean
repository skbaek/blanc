import Blanc.CL.TickMathInverse
import Mathlib.Data.Nat.Bitwise

/-!
# `TickMath` on 256-bit words

A word-level transcription of `getSqrtPriceAtTick`, `BitMath.mostSignificantBit` and
`getTickAtSqrtPrice` (v4-core `v4.0.0`), statement by statement, on `BitVec 256`: wrapping
`mul`/`add`/`sub`, logical `shl`/`shr`, arithmetic `sar` (`sshiftRight`), signed comparison
(`slt`), `signextend`, the `int24` narrowing (`setWidth 24`, read signed), the `uint160`
wrap of the domain check, and reverts (`none`). The theorems of this module prove the
transcription equal to the specification of `Blanc.CL.TickMath` on the contract's domain:
`getSqrtPriceAtTickW_eq` and `getTickAtSqrtPriceW_eq`.
-/

namespace Blanc.CL.TickMath

/-- An EVM word. -/
abbrev Word := BitVec 256

/-- A word literal. -/
abbrev w (n : Nat) : Word := BitVec.ofNat 256 n

/-- One line `if (absTick & bit != 0) price = (price * c) >> 128;` per constant, bit `2^i`. -/
def fwdStepsW (absTick : Word) : List Nat → Nat → Word → Word
  | [], _, price => price
  | c :: cs, i, price =>
      fwdStepsW absTick cs (i + 1)
        (if absTick &&& w (2 ^ i) ≠ 0 then (price * w c) >>> 128 else price)

/-- `getSqrtPriceAtTick(int24 tick)`; `none` is a revert. The argument is the `int24` value. -/
def getSqrtPriceAtTickW (tick24 : Int) : Option Word :=
  let tick0 : Word := BitVec.ofInt 256 tick24
  -- `tick := signextend(2, tick)`
  let tick : Word := BitVec.signExtend 256 (BitVec.setWidth 24 tick0)
  -- `mask := sar(255, tick)`; `absTick := xor(mask, add(mask, tick))`
  let mask : Word := tick.sshiftRight 255
  let absTick : Word := mask ^^^ (mask + tick)
  -- `if (absTick > uint256(int256(MAX_TICK))) revert`
  if absTick.toNat > 887272 then none
  else
    -- `price := xor(shl(128, 1), mul(xor(shl(128, 1), c0), and(absTick, 0x1)))`
    let one128 : Word := w 1 <<< 128
    let price : Word :=
      one128 ^^^ ((one128 ^^^ w 0xfffcb933bd6fad37aa2d162d1a594001) * (absTick &&& w 1))
    let price := fwdStepsW absTick tickConsts.tail 1 price
    -- `if sgt(tick, 0) { price := div(not(0), price) }`
    let price : Word := if (w 0).slt tick then (~~~(w 0)) / price else price
    -- `sqrtPriceX96 := shr(32, add(price, sub(shl(32, 1), 1)))`
    some ((price + ((w 1 <<< 32) - w 1)) >>> 32)

/-- `byte(i, x)`. -/
def byteW (i x : Word) : Word :=
  if i.toNat < 32 then (x >>> (8 * (31 - i.toNat))) &&& w 0xff else w 0

/-- `lt(a, b)` as a word. -/
def ltW (a b : Word) : Word := if a.toNat < b.toNat then w 1 else w 0

/-- `BitMath.mostSignificantBit(x)` (Solady's `LibBit.fls` lookup), for `x > 0`. -/
def msbW (x : Word) : Word :=
  let r := ltW (w 0xffffffffffffffffffffffffffffffff) x <<< 7
  let r := r ||| (ltW (w 0xffffffffffffffff) (x >>> r.toNat) <<< 6)
  let r := r ||| (ltW (w 0xffffffff) (x >>> r.toNat) <<< 5)
  let r := r ||| (ltW (w 0xffff) (x >>> r.toNat) <<< 4)
  let r := r ||| (ltW (w 0xff) (x >>> r.toNat) <<< 3)
  r ||| byteW (w 0x1f &&& (w 0x8421084210842108cc6318c6db6d54be >>> (x >>> r.toNat).toNat))
    (w 0x0706060506020500060203020504000106050205030304010505030400000000)

/-- The fourteen squaring blocks: `r := shr(127, mul(r, r)); f := shr(128, r);
log_2 := or(log_2, shl(50 + n, f)); r := shr(f, r)`, the last block without the final shift. -/
def logLoopW : Nat → Word → Word → Word
  | 0, _, l => l
  | n + 1, r, l =>
      let r := (r * r) >>> 127
      let f := r >>> 128
      let l := l ||| (f <<< (50 + n))
      logLoopW n (if n = 0 then r else r >>> f.toNat) l

/-- `if (msb >= 128) r = price >> (msb - 127); else r = price << (127 - msb);` -/
def regW (price msb : Word) : Word :=
  if 128 ≤ msb.toNat then price >>> (msb - w 127).toNat else price <<< (w 127 - msb).toNat

/-- `log_2` after the fourteen squaring blocks: `price = uint256(sqrtPriceX96) << 32`,
`msb = mostSignificantBit(price)`, `int256 log_2 = (int256(msb) - 128) << 64`. -/
def log2W (sqrtP : Nat) : Word :=
  logLoopW 14 (regW (w sqrtP <<< 32) (msbW (w sqrtP <<< 32)))
    ((msbW (w sqrtP <<< 32) - w 128) <<< 64)

/-- `int24((log_sqrt10001 - 3402992956809132418596140100660247210) >> 128)`. -/
def tickLowW (ls : Word) : Int :=
  (BitVec.setWidth 24 ((ls - w 3402992956809132418596140100660247210).sshiftRight 128)).toInt

/-- `int24((log_sqrt10001 + 291339464771989622907027621153398088495) >> 128)`. -/
def tickHiW (ls : Word) : Int :=
  (BitVec.setWidth 24 ((ls + w 291339464771989622907027621153398088495).sshiftRight 128)).toInt

/-- `getTickAtSqrtPrice(uint160 sqrtPriceX96)`; `none` is a revert. The argument is the
`uint160` value. -/
def getTickAtSqrtPriceW (sqrtP : Nat) : Option Int :=
  -- `if ((sqrtPriceX96 - MIN_SQRT_PRICE) > MAX_SQRT_PRICE_MINUS_MIN_SQRT_PRICE_MINUS_ONE)`,
  -- in `uint160`
  if (sqrtP + 2 ^ 160 - minSqrtPrice) % 2 ^ 160 > maxSqrtPrice - minSqrtPrice - 1 then none
  else
    -- `int256 log_sqrt10001 = log_2 * 255738958999603826347141`
    let ls : Word := log2W sqrtP * w 255738958999603826347141
    let lo := tickLowW ls
    let hi := tickHiW ls
    -- `tick = tickLow == tickHi ? tickLow : getSqrtPriceAtTick(tickHi) <= sqrtPriceX96 ? ...`
    if lo = hi then some lo
    else
      match getSqrtPriceAtTickW hi with
      | none => none
      | some s => if s.toNat ≤ sqrtP then some hi else some lo

/-! ## The forward function -/

theorem bmod24 {t : Int} (h1 : -2 ^ 23 ≤ t) (h2 : t < 2 ^ 23) : t.bmod (2 ^ 24) = t := by
  unfold Int.bmod
  dsimp only
  split <;> omega

theorem bmod256 {t : Int} (h1 : -2 ^ 255 ≤ t) (h2 : t < 2 ^ 255) : t.bmod (2 ^ 256) = t := by
  unfold Int.bmod
  dsimp only
  split <;> omega

/-- `signextend(2, ·)` is the identity on an `int24` value. -/
theorem signExtend_tick {t : Int} (h1 : -2 ^ 23 ≤ t) (h2 : t < 2 ^ 23) :
    BitVec.signExtend 256 (BitVec.setWidth 24 (BitVec.ofInt 256 t)) = BitVec.ofInt 256 t := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend, BitVec.toInt_setWidth, BitVec.toNat_ofInt, BitVec.toInt_ofInt,
    bmod256 (by omega) (by omega)]
  have hmin : min 256 24 = 24 := rfl
  rw [hmin]
  have : ((t % ((2 ^ 256 : Nat) : Int)).toNat : Int).bmod (2 ^ 24) = t.bmod (2 ^ 24) := by
    unfold Int.bmod
    dsimp only
    split <;> split <;> omega
  rw [this, bmod24 h1 h2, bmod24 h1 h2]

theorem toInt_ofInt_tick {t : Int} (h1 : -2 ^ 255 ≤ t) (h2 : t < 2 ^ 255) :
    (BitVec.ofInt 256 t).toInt = t := by
  rw [BitVec.toInt_ofInt, bmod256 h1 h2]

/-- `absTick := xor(mask, add(mask, tick))` with `mask := sar(255, tick)` is `|tick|`. -/
theorem absTick_toNat {t : Int} (h1 : -2 ^ 23 ≤ t) (h2 : t < 2 ^ 23) :
    ((BitVec.ofInt 256 t).sshiftRight 255 ^^^
      ((BitVec.ofInt 256 t).sshiftRight 255 + BitVec.ofInt 256 t)).toNat = t.natAbs := by
  have htick := toInt_ofInt_tick (t := t) (by omega) (by omega)
  have hmask : ((BitVec.ofInt 256 t).sshiftRight 255).toInt = t / 2 ^ 255 := by
    rw [BitVec.toInt_sshiftRight, htick, Int.shiftRight_eq_div_pow]
    rfl
  have htn : (BitVec.ofInt 256 t).toNat = (t % 2 ^ 256).toNat := by
    rw [BitVec.toNat_ofInt]
    rfl
  rcases Int.lt_or_le t 0 with hneg | hnonneg
  · have hm1 : (BitVec.ofInt 256 t).sshiftRight 255 = BitVec.allOnes 256 := by
      apply BitVec.eq_of_toInt_eq
      rw [hmask, BitVec.toInt_allOnes]
      rw [ite_eq_left (by decide)]
      omega
    rw [hm1, BitVec.allOnes_xor, BitVec.toNat_not, BitVec.toNat_add, BitVec.toNat_allOnes, htn]
    omega
  · have hm0 : (BitVec.ofInt 256 t).sshiftRight 255 = 0#256 := by
      apply BitVec.eq_of_toInt_eq
      rw [hmask, BitVec.toInt_zero]
      omega
    rw [hm0, BitVec.zero_add, BitVec.zero_xor, htn]
    omega

theorem toNat_w_of_lt {n : Nat} (h : n < 2 ^ 256) : (w n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem mulShr_word {x : Word} {c : Nat} (hx : x.toNat ≤ q128) (hc : c < 2 ^ 128) :
    ((x * w c) >>> 128).toNat = mulShr x.toNat c := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, toNat_w_of_lt (by omega),
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  · rfl
  · calc x.toNat * c < 2 ^ 128 * 2 ^ 128 :=
          Nat.mul_lt_mul_of_le_of_lt (by rw [← q128_eq]; exact hx) hc (by positivity)
      _ = 2 ^ 256 := by rw [← Nat.pow_add]

theorem tickConsts_lt : ∀ c ∈ tickConsts, c < 2 ^ 128 := by decide

theorem and_two_pow_ne_zero (A : Word) {i : Nat} (hi : i < 256) :
    (A &&& w (2 ^ i) ≠ 0) ↔ A.toNat / 2 ^ i % 2 = 1 := by
  have h0 : (0 : Word).toNat = 0 := rfl
  rw [ne_eq, ← BitVec.toNat_inj, BitVec.toNat_and, BitVec.toNat_ofNat, h0,
    Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) hi), Nat.and_two_pow,
    Nat.testBit_eq_decide_div_mod_eq]
  have : (2 : Nat) ^ i ≠ 0 := by positivity
  by_cases hb : A.toNat / 2 ^ i % 2 = 1
  · simp only [hb, decide_true, Bool.toNat_true, Nat.one_mul, this, not_false_eq_true]
  · simp only [hb, decide_false, Bool.toNat_false, Nat.zero_mul, not_true_eq_false]

theorem fwdStepsW_toNat (A : Word) :
    ∀ (cs : List Nat), (∀ c ∈ cs, c < 2 ^ 128) → ∀ (i : Nat), i + cs.length ≤ 256 →
      ∀ (p : Word), p.toNat ≤ q128 →
      (fwdStepsW A cs i p).toNat = ratioGo cs (A.toNat / 2 ^ i) p.toNat
  | [], _, _, _, _, _ => rfl
  | c :: cs, hcs, i, hi, p, hp => by
      have hc : c < 2 ^ 128 := hcs c (List.mem_cons_self ..)
      have ht : ∀ c' ∈ cs, c' < 2 ^ 128 := fun c' h => hcs c' (List.mem_cons_of_mem _ h)
      have hi' : i + 1 + cs.length ≤ 256 := by
        rw [List.length_cons] at hi
        omega
      rw [fwdStepsW, ratioGo_cons, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have hbit := and_two_pow_ne_zero A (i := i) (by rw [List.length_cons] at hi; omega)
      by_cases hb : A.toNat / 2 ^ i % 2 = 1
      · rw [ite_eq_left (hbit.mpr hb), ite_eq_left hb]
        have hstep := mulShr_word hp hc
        have hle : ((p * w c) >>> 128).toNat ≤ q128 := by
          rw [hstep]
          exact (mulShr_le _ (by rw [q128_eq]; omega)).trans hp
        rw [fwdStepsW_toNat A cs ht (i + 1) hi' _ hle, hstep]
      · rw [ite_eq_right (fun h => hb (hbit.mp h)), ite_eq_right hb]
        exact fwdStepsW_toNat A cs ht (i + 1) hi' p hp

theorem one_lt_ratioAll_tickConsts : 2 ≤ ratioAll tickConsts q128 := by decide

theorem two_le_ratioAtAbs (a : Nat) : 2 ≤ ratioAtAbs a :=
  Nat.le_trans one_lt_ratioAll_tickConsts (ratioAll_le_ratioGo tickConsts tickConsts_le a q128)

/-- The register before the reciprocal is `ratioAtAbs |tick|`. -/
theorem fwd_register_toNat (A : Word) :
    (fwdStepsW A tickConsts.tail 1
      ((w 1 <<< 128) ^^^ (((w 1 <<< 128) ^^^ w 0xfffcb933bd6fad37aa2d162d1a594001) *
        (A &&& w 1)))).toNat = ratioAtAbs A.toNat := by
  have h128 : (w 1 <<< 128 : Word) = w q128 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, toNat_w_of_lt (by decide), toNat_w_of_lt (by decide)]
    rfl
  have hand : (A &&& w 1) = if A.toNat % 2 = 1 then w 1 else w 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, toNat_w_of_lt (by decide), Nat.and_one_is_mod]
    split
    · rename_i h; rw [h, toNat_w_of_lt (by decide)]
    · rename_i h; rw [toNat_w_of_lt (by decide)]; omega
  have hinit : ((w 1 <<< 128) ^^^ (((w 1 <<< 128) ^^^ w 0xfffcb933bd6fad37aa2d162d1a594001) *
        (A &&& w 1)) : Word) =
      w (if A.toNat % 2 = 1 then mulShr q128 0xfffcb933bd6fad37aa2d162d1a594001 else q128) := by
    rw [hand, h128, mulShr_q128]
    split
    · rw [BitVec.mul_one, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    · have : (w 0 : Word) = 0#256 := rfl
      rw [this, BitVec.mul_zero, BitVec.xor_zero]
  rw [hinit, fwdStepsW_toNat A tickConsts.tail (fun c h => tickConsts_lt c (List.mem_of_mem_tail h))
    1 (by decide) _ (by
      rw [toNat_w_of_lt (by split <;> decide)]
      split
      · rw [mulShr_q128]; decide
      · exact Nat.le_refl _)]
  rw [toNat_w_of_lt (by split <;> decide), Nat.pow_one]
  rfl

theorem sqrtPriceAtTick_maxTick : sqrtPriceAtTick 887272 = maxSqrtPrice := by decide

/-- Every tick price fits the `uint160` the contract downcasts to. -/
theorem sqrtPriceAtTick_lt_two_pow_160 {t : Int} (h1 : -887272 ≤ t) (h2 : t ≤ 887272) :
    sqrtPriceAtTick t < 2 ^ 160 := by
  have hmax : sqrtPriceAtTick t ≤ maxSqrtPrice := by
    rcases Int.lt_or_eq_of_le h2 with hlt | heq
    · rw [← sqrtPriceAtTick_maxTick]
      exact Nat.le_of_lt (sqrtPriceAtTick_lt h1 hlt (by decide))
    · rw [heq, sqrtPriceAtTick_maxTick]
  exact Nat.lt_of_le_of_lt hmax (by decide)

/-- **The word-level `getSqrtPriceAtTick` is the specification** on `|tick| ≤ 887272`. -/
theorem getSqrtPriceAtTickW_eq {t : Int} (h1 : -887272 ≤ t) (h2 : t ≤ 887272) :
    getSqrtPriceAtTickW t = some (w (sqrtPriceAtTick t)) := by
  unfold getSqrtPriceAtTickW
  dsimp only
  rw [signExtend_tick (by omega) (by omega)]
  have habs := absTick_toNat (t := t) (by omega) (by omega)
  rw [ite_eq_right (by rw [habs]; omega)]
  congr 1
  apply BitVec.eq_of_toNat_eq
  generalize ((BitVec.ofInt 256 t).sshiftRight 255 ^^^
      ((BitVec.ofInt 256 t).sshiftRight 255 + BitVec.ofInt 256 t)) = A at habs
  have hreg := fwd_register_toNat A
  rw [habs] at hreg
  generalize (fwdStepsW A tickConsts.tail 1
      ((w 1 <<< 128) ^^^ (((w 1 <<< 128) ^^^ w 0xfffcb933bd6fad37aa2d162d1a594001) *
        (A &&& w 1)))) = R at hreg
  have hlo := two_le_ratioAtAbs t.natAbs
  have hhi := ratioAtAbs_le t.natAbs
  have hslt : (w 0).slt (BitVec.ofInt 256 t) = true ↔ 0 < t := by
    rw [BitVec.slt_iff_toInt_lt, toInt_ofInt_tick (by omega) (by omega)]
    rfl
  have hc32 : ((w 1 <<< 32) - w 1 : Word) = w 4294967295 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, toNat_w_of_lt (by decide),
      toNat_w_of_lt (by decide)]
    rfl
  rw [hc32, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_add,
    toNat_w_of_lt (by decide)]
  rw [toNat_w_of_lt (Nat.lt_trans (sqrtPriceAtTick_lt_two_pow_160 h1 h2) (by decide))]
  unfold sqrtPriceAtTick
  by_cases hpos : 0 < t
  · rw [ite_eq_left (hslt.mpr hpos), ite_eq_left hpos, BitVec.toNat_udiv, BitVec.toNat_not, hreg,
      toNat_w_of_lt (by decide)]
    have hq : (2 ^ 256 - 1 - 0) / ratioAtAbs t.natAbs ≤ (2 ^ 256 - 1) / 2 :=
      Nat.div_le_div_left hlo (by decide)
    have hM : u256Max = 2 ^ 256 - 1 - 0 := rfl
    rw [Nat.mod_eq_of_lt (by omega), hM]
  · rw [ite_eq_right (fun h => hpos (hslt.mp h)), ite_eq_right hpos, hreg,
      Nat.mod_eq_of_lt (by rw [q128_eq] at hhi; omega)]

/-! ## `BitMath.mostSignificantBit` -/

theorem or_eq_add_of_mod {a b k : Nat} (ha : a % 2 ^ k = 0) (hb : b < 2 ^ k) :
    a ||| b = a + b := by
  have e : a = 2 ^ k * (a / 2 ^ k) := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)).symm
  rw [e]
  exact (Nat.two_pow_add_eq_or_of_lt hb _).symm

theorem ltW_toNat (a b : Word) : (ltW a b).toNat = if a.toNat < b.toNat then 1 else 0 := by
  unfold ltW
  split <;> rfl

/-- One step of the binary search: from a register `r` (a multiple of `2^(j+1)`) with
`1 ≤ x / 2^r < 2^(2^(j+1))`, the next register keeps `1 ≤ x / 2^r' < 2^(2^j)`. -/
theorem msb_stage {x r : Word} {j c : Nat} (hj : j ≤ 7) (hc : c = 2 ^ (2 ^ j) - 1)
    (hr : r.toNat % 2 ^ (j + 1) = 0) (hr2 : r.toNat < 256)
    (h1 : 1 ≤ x.toNat / 2 ^ r.toNat) (h2 : x.toNat / 2 ^ r.toNat < 2 ^ (2 ^ (j + 1))) :
    (r ||| (ltW (w c) (x >>> r.toNat) <<< j)).toNat % 2 ^ j = 0 ∧
      (r ||| (ltW (w c) (x >>> r.toNat) <<< j)).toNat < 256 ∧
      1 ≤ x.toNat / 2 ^ (r ||| (ltW (w c) (x >>> r.toNat) <<< j)).toNat ∧
      x.toNat / 2 ^ (r ||| (ltW (w c) (x >>> r.toNat) <<< j)).toNat < 2 ^ (2 ^ j) := by
  have hB : (2 : Nat) ^ (2 ^ (j + 1)) = 2 ^ (2 ^ j) * 2 ^ (2 ^ j) := by
    rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
  have hBpos : 0 < (2 : Nat) ^ (2 ^ j) := by positivity
  have hc256 : c < 2 ^ 256 := by
    rw [hc]
    have : (2 : Nat) ^ (2 ^ j) ≤ 2 ^ 256 :=
      Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.pow_le_pow_right (by decide) hj)
        (by decide))
    omega
  have hj2 : (2 : Nat) ^ j ≤ 128 :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) hj) (by decide)
  have hj1 : (2 : Nat) ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ, Nat.mul_comm]
  generalize hy : x.toNat / 2 ^ r.toNat = y at h1 h2
  have hsh : (x >>> r.toNat).toNat = y := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hy]
  set b : Nat := if c < y then 1 else 0 with hb
  have hbit : (ltW (w c) (x >>> r.toNat) <<< j).toNat = b * 2 ^ j := by
    rw [BitVec.toNat_shiftLeft, ltW_toNat, toNat_w_of_lt hc256, hsh, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt]
    have : b ≤ 1 := by rw [hb]; split <;> omega
    calc b * 2 ^ j ≤ 1 * 128 := Nat.mul_le_mul this hj2
      _ < 2 ^ 256 := by decide
  have hor : (r ||| (ltW (w c) (x >>> r.toNat) <<< j)).toNat = r.toNat + b * 2 ^ j := by
    rw [BitVec.toNat_or, hbit]
    apply or_eq_add_of_mod hr
    have : b ≤ 1 := by rw [hb]; split <;> omega
    rw [hj1]
    have : b * 2 ^ j ≤ 1 * 2 ^ j := Nat.mul_le_mul_right _ this
    have : 0 < 2 ^ j := by positivity
    omega
  rw [hor]
  have hdiv : x.toNat / 2 ^ (r.toNat + b * 2 ^ j) = y / 2 ^ (b * 2 ^ j) := by
    rw [Nat.pow_add, ← Nat.div_div_eq_div_mul, hy]
  rw [hdiv]
  have hrj : r.toNat % 2 ^ j = 0 := by
    have : 2 ^ j ∣ 2 ^ (j + 1) := Nat.pow_dvd_pow 2 (by omega)
    exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero hr))
  have hr3 : r.toNat + 2 ^ j < 256 := by
    -- `r` is a multiple of `2^(j+1)` below 256
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hr
    have h256 : 256 = 2 ^ (j + 1) * (256 / 2 ^ (j + 1)) := by
      rw [Nat.mul_div_cancel']
      show 2 ^ (j + 1) ∣ 2 ^ 8
      exact Nat.pow_dvd_pow 2 (by omega)
    have hq' : q < 256 / 2 ^ (j + 1) := by
      rw [hq] at hr2
      have hpos : 0 < 2 ^ (j + 1) := by positivity
      rw [h256] at hr2
      exact Nat.lt_of_mul_lt_mul_left hr2
    have : 2 ^ (j + 1) * (q + 1) ≤ 2 ^ (j + 1) * (256 / 2 ^ (j + 1)) :=
      Nat.mul_le_mul_left _ hq'
    rw [hq]
    rw [Nat.mul_add, Nat.mul_one, ← h256] at this
    omega
  by_cases hcy : c < y
  · have hb1 : b = 1 := by rw [hb, ite_eq_left hcy]
    rw [hb1, Nat.one_mul]
    refine ⟨?_, by omega, ?_, ?_⟩
    · rw [Nat.add_mod, hrj, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · rw [Nat.le_div_iff_mul_le hBpos]; omega
    · rw [Nat.div_lt_iff_lt_mul hBpos, ← hB]; exact h2
  · have hb0 : b = 0 := by rw [hb, ite_eq_right hcy]
    rw [hb0, Nat.zero_mul, Nat.pow_zero, Nat.div_one, Nat.add_zero]
    exact ⟨hrj, hr2, h1, by omega⟩

/-- The final lookup of `mostSignificantBit` returns the index of the top bit of a byte. -/
theorem msb_byte_table : ∀ y < 256, 1 ≤ y →
    (byteW (w 0x1f &&& (w 0x8421084210842108cc6318c6db6d54be >>> y))
      (w 0x0706060506020500060203020504000106050205030304010505030400000000)).toNat < 8 ∧
    2 ^ (byteW (w 0x1f &&& (w 0x8421084210842108cc6318c6db6d54be >>> y))
      (w 0x0706060506020500060203020504000106050205030304010505030400000000)).toNat ≤ y ∧
    y < 2 ^ ((byteW (w 0x1f &&& (w 0x8421084210842108cc6318c6db6d54be >>> y))
      (w 0x0706060506020500060203020504000106050205030304010505030400000000)).toNat + 1) := by
  decide +kernel

/-- **`BitMath.mostSignificantBit` is `Nat.log2`** on every nonzero word. -/
theorem msbW_toNat {x : Word} (hx : 0 < x.toNat) : (msbW x).toNat = Nat.log2 x.toNat := by
  unfold msbW
  dsimp only
  have h0 : (ltW (w 0xffffffffffffffffffffffffffffffff) x <<< 7 : Word) =
      (0#256 ||| (ltW (w 0xffffffffffffffffffffffffffffffff) (x >>> (0#256).toNat) <<< 7)) := by
    rw [BitVec.zero_or]
    rfl
  rw [h0]
  have hx2 := x.isLt
  obtain ⟨a1, a2, a3, a4⟩ := msb_stage (x := x) (r := 0#256) (j := 7)
    (c := 0xffffffffffffffffffffffffffffffff) (by decide) (by decide)
    (by decide) (by decide) (by rw [BitVec.toNat_zero, Nat.pow_zero, Nat.div_one]; exact hx)
    (by rw [BitVec.toNat_zero, Nat.pow_zero, Nat.div_one]; exact hx2)
  generalize (0#256 ||| (ltW (w 0xffffffffffffffffffffffffffffffff) (x >>> (0#256).toNat) <<< 7))
    = r7 at a1 a2 a3 a4
  obtain ⟨b1, b2, b3, b4⟩ := msb_stage (x := x) (r := r7) (j := 6) (c := 0xffffffffffffffff)
    (by decide) (by decide) a1 a2 a3 a4
  generalize (r7 ||| (ltW (w 0xffffffffffffffff) (x >>> r7.toNat) <<< 6)) = r6 at b1 b2 b3 b4
  obtain ⟨c1, c2, c3, c4⟩ := msb_stage (x := x) (r := r6) (j := 5) (c := 0xffffffff)
    (by decide) (by decide) b1 b2 b3 b4
  generalize (r6 ||| (ltW (w 0xffffffff) (x >>> r6.toNat) <<< 5)) = r5 at c1 c2 c3 c4
  obtain ⟨d1, d2, d3, d4⟩ := msb_stage (x := x) (r := r5) (j := 4) (c := 0xffff)
    (by decide) (by decide) c1 c2 c3 c4
  generalize (r5 ||| (ltW (w 0xffff) (x >>> r5.toNat) <<< 4)) = r4 at d1 d2 d3 d4
  obtain ⟨e1, e2, e3, e4⟩ := msb_stage (x := x) (r := r4) (j := 3) (c := 0xff)
    (by decide) (by decide) d1 d2 d3 d4
  generalize (r4 ||| (ltW (w 0xff) (x >>> r4.toNat) <<< 3)) = r3 at e1 e2 e3 e4
  have hy : (x >>> r3.toNat).toNat = x.toNat / 2 ^ r3.toNat := by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  rw [hy]
  have e4' : x.toNat / 2 ^ r3.toNat < 256 := e4
  obtain ⟨t1, t2, t3⟩ := msb_byte_table _ e4' e3
  generalize (byteW (w 0x1f &&& (w 0x8421084210842108cc6318c6db6d54be >>> (x.toNat / 2 ^ r3.toNat)))
      (w 0x0706060506020500060203020504000106050205030304010505030400000000)) = tw at t1 t2 t3
  rw [BitVec.toNat_or, or_eq_add_of_mod (k := 3) e1 t1]
  symm
  rw [Nat.log2_eq_iff (by omega)]
  have hp : 0 < 2 ^ r3.toNat := by positivity
  constructor
  · rw [Nat.pow_add, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le hp).mp t2
  · rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm]
    exact (Nat.div_lt_iff_lt_mul hp).mp t3

/-! ## The inverse -/

theorem sq_word {r : Word} (hr : r.toNat < 2 ^ 128) :
    ((r * r) >>> 127).toNat = r.toNat * r.toNat / 2 ^ 127 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_mul, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt]
  calc r.toNat * r.toNat < 2 ^ 128 * 2 ^ 128 := Nat.mul_lt_mul'' hr hr
    _ = 2 ^ 256 := by rw [← Nat.pow_add]

/-- The fourteen squaring blocks on words add `logBits` to the accumulator. -/
theorem logLoopW_toNat (n : Nat) : n ≤ 14 → ∀ (r l : Word), r.toNat < 2 ^ 128 →
    l.toNat % 2 ^ (50 + n) = 0 → (logLoopW n r l).toNat = l.toNat + logBits n r.toNat := by
  induction n with
  | zero =>
      intro _ r l _ _
      show l.toNat = l.toNat + 0
      rfl
  | succ n ih =>
      intro hn r l hr hl
      have hsq := sq_word hr
      obtain ⟨hf, hr'⟩ := sq_step_bounds hr
      have hf' : ((r * r) >>> 127 >>> 128).toNat = r.toNat * r.toNat / 2 ^ 127 / 2 ^ 128 := by
        rw [BitVec.toNat_ushiftRight, hsq, Nat.shiftRight_eq_div_pow]
      have hpow : (2 : Nat) ^ (50 + n) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
      have hfl : ((r * r) >>> 127 >>> 128 <<< (50 + n)).toNat =
          r.toNat * r.toNat / 2 ^ 127 / 2 ^ 128 * 2 ^ (50 + n) := by
        rw [BitVec.toNat_shiftLeft, hf', Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
        calc r.toNat * r.toNat / 2 ^ 127 / 2 ^ 128 * 2 ^ (50 + n) ≤ 1 * 2 ^ 64 :=
              Nat.mul_le_mul hf hpow
          _ < 2 ^ 256 := by decide
      have hl' : (l ||| ((r * r) >>> 127 >>> 128 <<< (50 + n))).toNat =
          l.toNat + r.toNat * r.toNat / 2 ^ 127 / 2 ^ 128 * 2 ^ (50 + n) := by
        rw [BitVec.toNat_or, hfl]
        apply or_eq_add_of_mod (k := 50 + n + 1) hl
        have : (2 : Nat) ^ (50 + n + 1) = 2 * 2 ^ (50 + n) := by rw [Nat.pow_succ, Nat.mul_comm]
        rw [this]
        have := Nat.mul_le_mul_right (2 ^ (50 + n)) hf
        have : 0 < 2 ^ (50 + n) := by positivity
        omega
      show (logLoopW n _ _).toNat = _
      rw [logBits_succ]
      rcases n with _ | n
      · show (l ||| ((r * r) >>> 127 >>> 128 <<< (50 + 0))).toNat = _ + (_ + 0)
        rw [hl']
        omega
      · rw [ite_eq_right (by omega)]
        have hnext : ((r * r) >>> 127 >>> ((r * r) >>> 127 >>> 128).toNat).toNat =
            r.toNat * r.toNat / 2 ^ 127 / 2 ^ (r.toNat * r.toNat / 2 ^ 127 / 2 ^ 128) := by
          rw [BitVec.toNat_ushiftRight, hsq, hf', Nat.shiftRight_eq_div_pow]
        have hmod : (l ||| ((r * r) >>> 127 >>> 128 <<< (50 + (n + 1)))).toNat %
            2 ^ (50 + (n + 1)) = 0 := by
          rw [hl', Nat.add_mul_mod_self_right]
          have : 2 ^ (50 + (n + 1)) ∣ 2 ^ (50 + (n + 1) + 1) := Nat.pow_dvd_pow 2 (by omega)
          exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans this (Nat.dvd_of_mod_eq_zero hl))
        rw [ih (by omega) _ _ (by rw [hnext]; exact hr') hmod, hl', hnext]
        omega

theorem setWidth24_toInt {x : Word} {v : Int} (hx : x.toInt = v) (h1 : -2 ^ 23 ≤ v)
    (h2 : v < 2 ^ 23) : (BitVec.setWidth 24 x).toInt = v := by
  have e : x = BitVec.ofInt 256 v :=
    BitVec.eq_of_toInt_eq (by rw [hx, toInt_ofInt_tick (by omega) (by omega)])
  rw [e, BitVec.toInt_setWidth, BitVec.toNat_ofInt]
  unfold Int.bmod
  dsimp only
  split <;> omega

theorem log2_price_bounds {p : Nat} (hp1 : 2 ^ 32 ≤ p) (hp2 : p < 2 ^ 160) :
    64 ≤ Nat.log2 (p * 2 ^ 32) ∧ Nat.log2 (p * 2 ^ 32) ≤ 191 := by
  have hne : p * 2 ^ 32 ≠ 0 := by positivity
  constructor
  · rw [Nat.le_log2 hne]
    calc 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by rw [← Nat.pow_add]
      _ ≤ p * 2 ^ 32 := Nat.mul_le_mul_right _ hp1
  · have : Nat.log2 (p * 2 ^ 32) < 192 := by
      rw [Nat.log2_lt hne]
      calc p * 2 ^ 32 < 2 ^ 160 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
        _ = 2 ^ 192 := by rw [← Nat.pow_add]
    omega

theorem log2Q64_bounds {p : Nat} (hp1 : 2 ^ 32 ≤ p) (hp2 : p < 2 ^ 160) :
    -2 ^ 70 ≤ log2Q64 p ∧ log2Q64 p ≤ 2 ^ 70 := by
  obtain ⟨h1, h2⟩ := log2_price_bounds hp1 hp2
  have hb := logBits_normReg_lt (x := p * 2 ^ 32) (by positivity)
  unfold log2Q64
  constructor <;> omega

/-- The accumulator after the loop is `log2Q64 p` as a signed word. -/
theorem logWord_eq {p : Nat} (hp1 : 2 ^ 32 ≤ p) (hp2 : p < 2 ^ 160) :
    log2W p = BitVec.ofInt 256 (log2Q64 p) := by
  have hprice : (w p <<< 32 : Word).toNat = p * 2 ^ 32 := by
    rw [BitVec.toNat_shiftLeft, toNat_w_of_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
    calc p * 2 ^ 32 < 2 ^ 160 * 2 ^ 32 := Nat.mul_lt_mul_of_pos_right hp2 (by positivity)
      _ ≤ 2 ^ 256 := by decide
  have hne : p * 2 ^ 32 ≠ 0 := by positivity
  have hmsb : (msbW (w p <<< 32)).toNat = Nat.log2 (p * 2 ^ 32) := by
    rw [msbW_toNat (by rw [hprice]; omega), hprice]
  obtain ⟨hm1, hm2⟩ := log2_price_bounds hp1 hp2
  generalize hm : Nat.log2 (p * 2 ^ 32) = m at hmsb hm1 hm2
  have hreg : (regW (w p <<< 32) (msbW (w p <<< 32))).toNat = normReg (p * 2 ^ 32) m := by
    unfold normReg regW
    rw [hmsb]
    split
    · rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, hmsb, toNat_w_of_lt (by decide), hprice,
        Nat.shiftRight_eq_div_pow]
      have e : (2 ^ 256 - 127 + m) % 2 ^ 256 = m - 127 := by omega
      rw [e]
    · rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hmsb, toNat_w_of_lt (by decide), hprice,
        Nat.shiftLeft_eq]
      have e : (2 ^ 256 - m + 127) % 2 ^ 256 = 127 - m := by omega
      rw [e, Nat.mod_eq_of_lt]
      have := normReg_lt hne
      rw [hm] at this
      unfold normReg at this
      rw [ite_eq_right (by omega)] at this
      omega
  have hregb : normReg (p * 2 ^ 32) m < 2 ^ 128 := by
    have := normReg_lt hne
    rw [hm] at this
    exact this
  have hl0 : ((msbW (w p <<< 32) - w 128) <<< 64 : Word).toNat =
      (2 ^ 256 - 128 + m) % 2 ^ 256 * 2 ^ 64 % 2 ^ 256 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_sub, hmsb, toNat_w_of_lt (by decide),
      Nat.shiftLeft_eq]
  apply BitVec.eq_of_toNat_eq
  unfold log2W
  rw [logLoopW_toNat 14 (by decide) _ _ (by rw [hreg]; exact hregb) (by rw [hl0]; omega), hreg,
    hl0, BitVec.toNat_ofInt]
  have hb := logBits_lt 14 hregb
  unfold log2Q64
  rw [hm]
  generalize logBits 14 (normReg (p * 2 ^ 32) m) = b at hb ⊢
  have hb' : b < 2 ^ 64 := hb
  push_cast
  omega

theorem toInt_w_small {n : Nat} (h : n < 2 ^ 255) : (w n).toInt = n := by
  rw [BitVec.toInt_eq_toNat_bmod, toNat_w_of_lt (by omega)]
  unfold Int.bmod
  dsimp only
  split <;> omega

/-- The two candidates on words are `tickLow` and `tickHigh`. -/
theorem candidatesW_eq {p : Nat} (hp1 : 2 ^ 32 ≤ p) (hp2 : p < 2 ^ 160) :
    tickLowW (BitVec.ofInt 256 (log2Q64 p) * w 255738958999603826347141) = tickLow p ∧
    tickHiW (BitVec.ofInt 256 (log2Q64 p) * w 255738958999603826347141) = tickHigh p := by
  obtain ⟨hL1, hL2⟩ := log2Q64_bounds hp1 hp2
  have hL : (BitVec.ofInt 256 (log2Q64 p)).toInt = log2Q64 p :=
    toInt_ofInt_tick (by omega) (by omega)
  have hK := toInt_w_small (n := 255738958999603826347141) (by decide)
  have hA := toInt_w_small (n := 3402992956809132418596140100660247210) (by decide)
  have hB := toInt_w_small (n := 291339464771989622907027621153398088495) (by decide)
  have hls : (BitVec.ofInt 256 (log2Q64 p) * w 255738958999603826347141).toInt =
      log2Q64 p * logScale := by
    rw [BitVec.toInt_mul, hL, hK]
    have e : ((255738958999603826347141 : Nat) : Int) = logScale := rfl
    rw [e]
    exact bmod256 (by unfold logScale; omega) (by unfold logScale; omega)
  constructor
  · unfold tickLowW
    apply setWidth24_toInt
    · rw [BitVec.toInt_sshiftRight, BitVec.toInt_sub, hls, hA]
      unfold tickLow
      congr 1
      exact bmod256 (by unfold logScale; push_cast; omega) (by unfold logScale; push_cast; omega)
    · unfold tickLow lowOffset logScale
      rw [Int.shiftRight_eq_div_pow]
      push_cast
      omega
    · unfold tickLow lowOffset logScale
      rw [Int.shiftRight_eq_div_pow]
      push_cast
      omega
  · unfold tickHiW
    apply setWidth24_toInt
    · rw [BitVec.toInt_sshiftRight, BitVec.toInt_add, hls, hB]
      unfold tickHigh
      congr 1
      exact bmod256 (by unfold logScale; push_cast; omega) (by unfold logScale; push_cast; omega)
    · unfold tickHigh highOffset logScale
      rw [Int.shiftRight_eq_div_pow]
      push_cast
      omega
    · unfold tickHigh highOffset logScale
      rw [Int.shiftRight_eq_div_pow]
      push_cast
      omega

theorem tickHigh_range {p : Nat} (hp1 : minSqrtPrice ≤ p) (hp2 : p < maxSqrtPrice) :
    -887272 ≤ tickHigh p ∧ tickHigh p ≤ 887272 := by
  have e1 : tickHigh minSqrtPrice = -887272 := by decide +kernel
  have e2 : tickHigh (maxSqrtPrice - 1) = 887272 := by decide +kernel
  have hmin : 0 < minSqrtPrice := by decide
  constructor
  · rw [← e1]; exact tickHigh_mono hmin hp1
  · rw [← e2]; exact tickHigh_mono (by omega) (by omega)

/-- **The word-level `getTickAtSqrtPrice` is the specification** on its domain
`MIN_SQRT_PRICE ≤ p < MAX_SQRT_PRICE`. -/
theorem getTickAtSqrtPriceW_eq {p : Nat} (hp1 : minSqrtPrice ≤ p) (hp2 : p < maxSqrtPrice) :
    getTickAtSqrtPriceW p = some (tickAtSqrtPrice p) := by
  have hmin : minSqrtPrice = 4295128739 := rfl
  have hmax : maxSqrtPrice = 1461446703485210103287273052203988822378723970342 := rfl
  have hp1' : 2 ^ 32 ≤ p := by omega
  have hp2' : p < 2 ^ 160 := by omega
  unfold getTickAtSqrtPriceW
  rw [ite_eq_right (by omega)]
  obtain ⟨hlo, hhi⟩ := candidatesW_eq hp1' hp2'
  simp only [logWord_eq hp1' hp2', hlo, hhi]
  unfold tickAtSqrtPrice
  obtain ⟨hr1, hr2⟩ := tickHigh_range hp1 hp2
  have hw := toNat_w_of_lt (Nat.lt_trans (sqrtPriceAtTick_lt_two_pow_160 hr1 hr2) (by decide))
  by_cases hc : tickLow p = tickHigh p
  · simp only [hc, ↓reduceIte]
  · simp only [hc, ↓reduceIte, getSqrtPriceAtTickW_eq hr1 hr2, hw]
    by_cases hd : sqrtPriceAtTick (tickHigh p) ≤ p
    · simp only [hd, ↓reduceIte]
    · simp only [hd, ↓reduceIte]

/-- Outside its domain, among `uint160` values, the word-level inverse reverts. -/
theorem getTickAtSqrtPriceW_revert {p : Nat} (hp : p < 2 ^ 160)
    (hout : p < minSqrtPrice ∨ maxSqrtPrice ≤ p) : getTickAtSqrtPriceW p = none := by
  have hmin : minSqrtPrice = 4295128739 := rfl
  have hmax : maxSqrtPrice = 1461446703485210103287273052203988822378723970342 := rfl
  unfold getTickAtSqrtPriceW
  rw [ite_eq_left (by omega)]

/-- Outside `|tick| ≤ 887272`, among `int24` values, the word-level forward function reverts. -/
theorem getSqrtPriceAtTickW_revert {t : Int} (h1 : -2 ^ 23 ≤ t) (h2 : t < 2 ^ 23)
    (hout : t < -887272 ∨ 887272 < t) : getSqrtPriceAtTickW t = none := by
  unfold getSqrtPriceAtTickW
  dsimp only
  rw [signExtend_tick h1 h2, ite_eq_left (by rw [absTick_toNat h1 h2]; omega)]

end Blanc.CL.TickMath
