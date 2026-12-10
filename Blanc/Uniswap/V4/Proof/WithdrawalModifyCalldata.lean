import Blanc.Uniswap.V4.Proof.WithdrawalCallbackGas
import Blanc.Lift.UniswapV4.PoolManager.LayoutBridge

/-!
# W12: the call data of the withdrawal's `modifyLiquidity`, read as fields

`Lp.withdrawal_opens_modify` hands the manager's `modifyLiquidity` the call data
`Lp.modifyCalldata W t x`, written as the position manager's bytecode builds it: three storage
words masked, shifted and sign-extended. This module reads it as what it encodes
(`Lp.modifyCalldata_eq`): the ABI encoding of

* the pool key the token's record names (`Lp.poolKey W t`: the two currencies, the fee, the tick
  spacing and the hook),
* the range of the token's position (`Lp.position W t`: its two ticks),
* the liquidity delta `−x`,
* the token as salt, and
* empty hook data (the offset `0x140` and the length `0`),

after the selector of `modifyLiquidity` (`modifyLiquidityCalldata`). No premise is needed: the
equation holds for every world, token and amount.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (tickOf intW intW_tickOf tickOf_intW intW_toBytes
  toInt_signextend_two wrapI24_emod hashSlot_mapPre hashSlot_mapPre_zero)

/-- **The ABI encoding of `modifyLiquidity(key, params, "")`**: the selector, the key's five
fields, the parameters' two ticks, liquidity delta and salt, the offset of the hook data
(`0x140`) and its length (`0`). -/
def modifyLiquidityCalldata (k : PoolKey) (lo hi : TickIndex) (delta : Int) (salt : U256) : Bytes :=
  (wordOf selModifyLiquidity).drop 28 ++ addrWord k.currency0 ++ addrWord k.currency1 ++
    wordOf k.fee ++ intWord k.tickSpacing ++ addrWord k.hooks ++ intWord lo ++ intWord hi ++
    intWord delta ++ salt.toBytes ++ wordOf 0x140 ++ wordOf 0

/-! ### Words -/

/-- A word masked to an address twice is the address of the word, as the statement reads it. -/
theorem and_and_mask160 (x : U256) :
    U256.and (U256.and x addrMask) addrMask = (wordAddr x.toNat).toU256 := by
  rw [and_mask160 x, and_mask160_addr, PoolManager.wordAddr_eq_toAddress]

/-- The same, masked from the left first (how the bytecode reads the hook). -/
theorem and_mask160_and_mask160 (x : U256) :
    U256.and (U256.and addrMask (U256.and addrMask x)) addrMask = (wordAddr x.toNat).toU256 := by
  rw [mask160_and, mask160_and, toAddress_toU256, and_mask160_addr,
    PoolManager.wordAddr_eq_toAddress]

/-- `SIGNEXTEND 2` of a word that is already an `int24`'s word. -/
theorem signextend_two_idem (x : U256) :
    U256.signextend 2 (U256.signextend 2 x) = U256.signextend 2 x := by
  rw [← intW_tickOf x, ← intW_tickOf (intW (tickOf x).val), tickOf_intW]

/-- The `int24` a word's bits `[lo, lo + 24)` hold, as the statement reads it
(`TickIndex.ofInt (wrapI 24 (bits · lo 24))`), is the `int24` of the word shifted right. -/
theorem tickOf_shiftRight (x : U256) (lo : Nat) :
    tickOf (x >>> lo) = TickIndex.ofInt (Blanc.CL.wrapI 24 (bits x.toNat lo 24)) := by
  have hl : (tickOf (x >>> lo)).val = Int.bmod (x >>> lo).toNat (2 ^ 24) :=
    toInt_signextend_two _
  apply Subtype.ext
  rw [hl]
  unfold TickIndex.ofInt
  dsimp only
  rw [Blanc.CL.wrapI_of_inI (by decide) (Blanc.CL.wrapI_inI (by decide) _),
    U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
    ← wrapI24_emod ((x.toNat / 2 ^ lo : Nat) : Int)]
  unfold bits
  rw [Int.natCast_mod]
  rfl

/-- The bytes of a sign-extended `int24` word are the statement's word of its `int24`. -/
theorem signextend_toBytes (x : U256) (lo : Nat) :
    (U256.signextend 2 (x >>> lo)).toBytes =
      intWord (TickIndex.ofInt (Blanc.CL.wrapI 24 (bits x.toNat lo 24))).val := by
  rw [← tickOf_shiftRight, ← intW_toBytes, intW_tickOf]

/-- A 24-bit field masked twice is the field, as the statement reads it. -/
theorem and_and_mask24 (x : U256) (lo : Nat) :
    U256.and (U256.and (x >>> lo) 0xffffff) 0xffffff = (bits x.toNat lo 24).toU256 := by
  apply U256.toNat_inj
  have hm : (0xffffff : U256).toNat = 2 ^ 24 - 1 := rfl
  have hb : bits x.toNat lo 24 < 2 ^ 256 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  rw [U256.toNat_and, U256.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod,
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod, U256.toNat_shiftRight,
    Nat.shiftRight_eq_div_pow, U256.toNat_toU256_of_lt hb]
  rfl

/-- The word `0 − x` is the statement's word of `−x`. -/
theorem zero_sub_toBytes (x : Nat) : (0x0 - x.toU256 : U256).toBytes = intWord (-(x : Int)) := by
  rw [← intW_toBytes]
  congr 1
  apply U256.toNat_inj
  rw [PoolManager.intW_toNat, U256.toNat_sub, show (0x0 : U256).toNat = 0 from rfl,
    U256.toNat_toU256, Nat.lowBits_eq]
  unfold Blanc.CL.wrapU
  have hm : x % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (by decide)
  have he : (-(x : Int)) % (2 ^ 256 : Int) =
      (((2 ^ 256 + 0 - x % 2 ^ 256) % 2 ^ 256 : Nat) : Int) := by
    omega
  rw [he]
  rfl

/-! ### The position manager's words -/

/-- The token's record word is the position manager's storage word at `positionInfo[t]`. -/
theorem Posm.info_eq (W : World) (t : U256) :
    Posm.info W t = (Posm.word W (keccakTwoWords t 0x9)).toNat := by
  unfold Posm.info
  rw [Posm.sload_hash, Posm.tokenPre_eq]
  rfl

/-- The pool id's 25 bytes, left-aligned, are the record word with its low seven bytes cleared. -/
theorem poolIdWord_eq (x : U256) :
    wordOf (bits x.toNat 56 200 * 2 ^ 56) =
      (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 x).toBytes := by
  unfold wordOf
  congr 1
  apply U256.toNat_inj
  have hx := U256.toNat_lt x
  have hb : bits x.toNat 56 200 * 2 ^ 56 < 2 ^ 256 := by
    unfold bits
    omega
  rw [U256.toNat_toU256_of_lt hb, U256.toNat_and,
    show (0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 : U256).toNat =
      (2 ^ 200 - 1) * 2 ^ 56 from by decide +kernel]
  unfold bits
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, Nat.testBit_two_pow_sub_one]
  by_cases h56 : 56 ≤ i
  · have e : i - 56 + 56 = i := by omega
    by_cases h256 : i < 256
    · simp only [h56, decide_true, Bool.true_and, e, show i - 56 < 200 by omega]
    · have hf : x.toNat.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega)))
      simp only [h56, decide_true, Bool.true_and, e, hf, Bool.and_false]
  · simp only [h56, decide_false, Bool.false_and]

/-- The slot of `poolKeys[id25]` for the token's record, as the bytecode hashes it. -/
theorem Posm.poolKeySlot_eq (W : World) (t : U256) (j : Nat) (hj : j < 2 ^ 256) :
    hashSlot (Posm.poolKeyPre W t) j =
      (keccakTwoWords
        (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000
          (Posm.word W (keccakTwoWords t 0x9))) 0xa + Nat.toU256 j).toNat := by
  unfold Posm.poolKeyPre
  rw [Posm.info_eq, poolIdWord_eq]
  exact hashSlot_mapPre _ 0xa j hj

/-- A word of the position manager's storage, read as the statement reads it. -/
theorem Posm.sload_toNat (W : World) (s : U256) :
    sload Posm.addr W s.toNat = (Posm.word W s).toNat := by
  unfold sload Posm.word
  rw [toU256_toNat]

/-- The first word of the token's pool key (`currency0`), as the bytecode reads it. -/
theorem Lp.poolKey_word0 (W : World) (t : U256) :
    sload Posm.addr W (hashSlot (Posm.poolKeyPre W t) 0) =
      (Posm.word W (keccakTwoWords
        (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000
          (Posm.word W (keccakTwoWords t 0x9))) 0xa)).toNat := by
  rw [Posm.poolKeySlot_eq W t 0 (by decide), show Nat.toU256 0 = (0 : U256) from rfl,
    U256.add_zero, Posm.sload_toNat]

/-- The second word (`tickSpacing | fee | currency1`). -/
theorem Lp.poolKey_word1 (W : World) (t : U256) :
    sload Posm.addr W ((hashSlot (Posm.poolKeyPre W t) 0 + 1) % 2 ^ 256) =
      (Posm.word W (keccakTwoWords
        (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000
          (Posm.word W (keccakTwoWords t 0x9))) 0xa + 0x1)).toNat := by
  rw [Posm.poolKeySlot_eq W t 0 (by decide), show Nat.toU256 0 = (0 : U256) from rfl,
    U256.add_zero, ← PoolManager.toNat_add_toU256 _ (j := 1) (by decide), Posm.sload_toNat]
  rfl

/-- The third word (`hooks`). -/
theorem Lp.poolKey_word2 (W : World) (t : U256) :
    sload Posm.addr W ((hashSlot (Posm.poolKeyPre W t) 0 + 2) % 2 ^ 256) =
      (Posm.word W (keccakTwoWords
        (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000
          (Posm.word W (keccakTwoWords t 0x9))) 0xa + 0x2)).toNat := by
  rw [Posm.poolKeySlot_eq W t 0 (by decide), show Nat.toU256 0 = (0 : U256) from rfl,
    U256.add_zero, ← PoolManager.toNat_add_toU256 _ (j := 2) (by decide), Posm.sload_toNat]
  rfl

/-! ### The call data, as fields -/

/-- **The withdrawal's `modifyLiquidity` call data is the ABI encoding of the token's pool key and
range, the liquidity delta `−x`, the token as salt, and empty hook data.** For every world `W`,
token `t` and amount `x`. -/
theorem Lp.modifyCalldata_eq (W : World) (t : U256) (x : Nat) :
    Lp.modifyCalldata W t x =
      modifyLiquidityCalldata (Lp.poolKey W t) (Lp.position W t).lo (Lp.position W t).hi
        (-(x : Int)) t := by
  have hsel : (wordOf selModifyLiquidity).drop 28 = [0x5a, 0x6b, 0xcf, 0xda] := by decide +kernel
  unfold modifyLiquidityCalldata Lp.modifyCalldata PositionManager.GasCallback.modifyCalldata
  unfold Lp.position Lp.poolKey filedUnder
  dsimp only [Lp.vals, Lp.valsWith]
  rw [show mapPre (wordOf (bits (Posm.info W t) 56 200 * 2 ^ 56)) Posm.poolKeysBase =
    Posm.poolKeyPre W t from rfl]
  rw [hsel, Lp.poolKey_word0, Lp.poolKey_word1, Lp.poolKey_word2, Posm.info_eq]
  rw [and_and_mask160, and_and_mask160, and_and_mask24, and_mask160_and_mask160,
    signextend_two_idem, signextend_two_idem, signextend_two_idem, signextend_two_idem,
    signextend_toBytes, signextend_toBytes, signextend_toBytes, zero_sub_toBytes]
  rfl

end Blanc.V4
