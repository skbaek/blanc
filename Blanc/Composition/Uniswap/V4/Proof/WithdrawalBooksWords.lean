import Blanc.Uniswap.V4.Proof.WithdrawalBooks
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExactSlots

/-!
# The walk's accounting conditions, from the manager's books

The gas walk of a withdrawal's `modifyLiquidity` call takes, as hypotheses over the frame's own
words, what it needs of the manager's books (`Lp.ModifyOwed`, `GasModify.TickFacts`, the two
alignment tests, the transient words it finds clear; `WithdrawalModifyGas.lean`). This module
derives them, word by word, from what the books say of the token's position in the statements'
vocabulary (`PositionBooked`, `WithdrawalBooks.lean`) and from the lock facts at the world the
withdrawal starts in.

* `Lp.modifyOwed_of_booked`: the head's five facts (`Lp.ModifyOwed`).
* `Lp.tickFacts_of_booked`: the two tick updates' eight tests (`GasModify.TickFacts`).
* `Lp.modify_aligned`: both ticks of the range are multiples of the spacing, as the flip test
  reads them.
* `Lp.takeKey_eq`, `Lp.takeKeys_apart`: the two slots TAKE_PAIR reads are the position manager's
  delta slots in the pool's two currencies; they differ from each other, from the delta count's
  slot and from the lock flag's.
* `Lp.callbackWorld_delta_clear`, `Lp.callbackWorld_count_clear`: where the callback is entered
  from a locked world that carries the lock facts, those delta words and the count are zero.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (intW)
open Blanc.Lift.UniswapV4.PoolManager.GasModify
open Blanc.Lift.UniswapV4.PositionManager.GasCallback

/-! ### Words -/

/-- A word below `2^n`, shifted right by `n` bits, is zero. -/
theorem shiftRight_eq_zero_of_lt {w : U256} {n : Nat} (h : w.toNat < 2 ^ n) : w >>> n = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]
  rfl

/-- The low sixteen bytes of a word, read unsigned. -/
theorem toNat_and_low128 (w : U256) :
    (U256.and w 0xffffffffffffffffffffffffffffffff).toNat = w.toNat % 2 ^ 128 := by
  rw [U256.toNat_and,
    show (0xffffffffffffffffffffffffffffffff : U256).toNat = 2 ^ 128 - 1 from by decide +kernel,
    Nat.and_two_pow_sub_one_eq_mod]

/-- **The word of `−x`**, for `0 < x ≤ 2^127`: its signed and unsigned readings, and that it is
its own sign extension from sixteen bytes. -/
theorem negWord_facts {x : Nat} (hx : 0 < x) (small : x ≤ 2 ^ 127) :
    (intW (-(x : Int))).toInt = -(x : Int) ∧ (intW (-(x : Int))).toNat = 2 ^ 256 - x ∧
      U256.signextend 0xf (intW (-(x : Int))) = intW (-(x : Int)) := by
  refine ⟨toInt_intW (by omega) (by omega), ?_, signextend_intW128 (by omega) (by omega)⟩
  have h := Blanc.CL.wrapU_emod 256 (-(x : Int))
  rw [PoolManager.intW_toNat]
  omega

/-- A word that reads as an `int128` passes both tests of the `int128` cast. -/
theorem int128_window {n : U256} (h : Blanc.CL.InI 128 n.toInt) :
    U256.sgtCheck n 0x7fffffffffffffffffffffffffffffff = 0 ∧
      U256.sltCheck n 0xffffffffffffffffffffffffffffffff80000000000000000000000000000000 = 0 := by
  obtain ⟨h1, h2⟩ := h
  rw [show (128 : Nat) - 1 = 127 from rfl] at h1 h2
  rw [U256.sgtCheck_eq_zero_iff, U256.sltCheck_eq_zero_iff,
    show (0x7fffffffffffffffffffffffffffffff : U256).toInt = 2 ^ 127 - 1 from by decide +kernel,
    show (0xffffffffffffffffffffffffffffffff80000000000000000000000000000000 : U256).toInt =
      -2 ^ 127 from by decide +kernel]
  constructor <;> omega

/-- The high half of a word, sign-extended from sixteen bytes, reads as the high half. -/
theorem toInt_highHalf (w : U256) :
    (U256.signextend 0xf (U256.arithmeticShiftRight w (U256.toNat 0x80))).toInt =
      (w.arithmeticShiftRight 128).toInt ∧
    Blanc.CL.InI 128 (w.arithmeticShiftRight 128).toInt := by
  have e := PoolManager.toInt_sx15 (w.arithmeticShiftRight 128)
  rw [show Bytes.toU256 [15] = (0xf : U256) from by decide] at e
  have lo := U256.le_toInt w
  have hi := U256.toInt_lt w
  have half : (w.arithmeticShiftRight 128).toInt = w.toInt / 2 ^ 128 := by
    rw [U256.toInt_arithmeticShiftRight, Int.shiftRight_eq_div_pow]
    rfl
  have inI : Blanc.CL.InI 128 (w.arithmeticShiftRight 128).toInt := by
    unfold Blanc.CL.InI
    rw [show (128 : Nat) - 1 = 127 from rfl, half]
    constructor <;> omega
  refine ⟨?_, inI⟩
  rw [show U256.toNat 0x80 = 128 from rfl, e]
  obtain ⟨i1, i2⟩ := inI
  exact PoolManager.bmod_eq_self (k := 128) (by decide) i1 i2

/-- **A tick's gross liquidity less the amount removed**, as the walk computes it: the low half of
the tick's first word plus the word of `−x`, which does not carry when the gross covers `x`. -/
theorem grossLess_toNat {w : U256} {x : Nat} (hx : 0 < x) (small : x ≤ 2 ^ 127)
    (enough : x ≤ w.toNat % 2 ^ 128) :
    ((U256.and (U256.and w 0xffffffffffffffffffffffffffffffff)
      0xffffffffffffffffffffffffffffffff) + intW (-(x : Int))).toNat = w.toNat % 2 ^ 128 - x := by
  rw [WordBits.toNat_add_lt, toNat_and_low128, toNat_and_low128, (negWord_facts hx small).2.1]
  omega

/-! ### The frame's words -/

/-- A storage word of the manager where the callback is entered is the word where the withdrawal
starts. -/
theorem Lp.sget_callbackWorld {ctx : CallContext} (W : World) (a : Address)
    (hrec : ctx.recipient = manager) (s : U256) (o : Address := Posm.addr) :
    sget (Lp.callbackWorld W a o) ctx s = PoolManager.liftWord W s := by
  unfold sget PoolManager.liftWord
  rw [hrec]
  rfl

/-- A tick's gross and net liquidity, as halves of the first word of its record. -/
theorem tickInfo_halves (w : World) (k : PoolKey) (tk : TickIndex) :
    (tickInfo w k tk.val).liquidityGross =
        (PoolManager.liftWord w (PoolManager.tickSlot (PoolManager.liftBase k)
          (intW tk.val))).toNat % 2 ^ 128 ∧
      (tickInfo w k tk.val).liquidityNet =
        ((PoolManager.liftWord w (PoolManager.tickSlot (PoolManager.liftBase k)
          (intW tk.val))).arithmeticShiftRight 128).toInt := by
  have z : PoolManager.tickWord (PoolManager.liftBase k) (intW tk.val) 0 =
      PoolManager.tickSlot (PoolManager.liftBase k) (intW tk.val) := by
    unfold PoolManager.tickWord
    rw [show Nat.toU256 (0 : Fin 3).val = (0 : U256) from rfl, U256.add_zero]
  have h := PoolManager.tickInfo_eq w k (intW tk.val)
  rw [PoolManager.tickOf_intW, z] at h
  rw [h]
  exact ⟨PoolManager.toNat_and_lowMask _ (by decide), rfl⟩

/-! ### The head's facts -/

/-- **The head's five facts, from the books.** A token whose position the books hold with
liquidity (`PositionBooked`), and an amount at most that liquidity: the pool is initialized, the
amount is at most `2^127`, and the range is ordered and inside the tick bounds. -/
theorem Lp.modifyOwed_of_booked {W : World} {a o : Address} {t : U256} {x : Nat}
    {ctx : CallContext} (booked : PositionBooked W (Lp.positionFor W t o))
    (part : x ≤ positionLiquidity W (Lp.positionFor W t o)) (hcd : ctx.calldata = Lp.modifyCalldata W t x)
    (hrec : ctx.recipient = manager) : Lp.ModifyOwed W a t x ctx o := by
  refine ⟨?_, ?_, booked.range.1, booked.range.2.1, booked.range.2.2⟩
  · rw [U256.eqCheck_eq_zero_iff]
    intro zero
    have hn := congrArg U256.toNat zero
    unfold priceWord Blanc.Lift.UniswapV4.PoolManager.GasModify.slot0 at hn
    rw [Lp.modify_poolSlot hcd, Lp.sget_callbackWorld W a hrec _ o, U256.toNat_and,
      show (0xffffffffffffffffffffffffffffffffffffffff : U256).toNat = 2 ^ 160 - 1 from
        by decide +kernel,
      Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod, show (0 : U256).toNat = 0 from rfl] at hn
    have price : Blanc.CL.TickMath.minSqrtPrice ≤ sqrtPrice W (Lp.poolKey W t) := booked.price.1
    rw [PoolManager.sqrtPrice_eq, PoolManager.toNat_and_lowMask _ (by decide), hn] at price
    exact absurd price (by decide)
  · have liq : x ≤ positionLiquidity W (Lp.positionFor W t o) := part
    have gross := booked.lowerGross
    omega

/-! ### The two tick updates -/

/-- **The two ticks' first words as the walk reads them** where the callback is entered: the
lower tick's word and the upper tick's (read after the lower tick's is written, at a distinct
word) are the records' first words where the withdrawal starts. -/
theorem Lp.tickWords_callback {W : World} {a o : Address} {t : U256} {x : Nat}
    {ctx : CallContext} (apart : Lp.WordsApart W t o)
    (hcd : ctx.calldata = Lp.modifyCalldata W t x) (hrec : ctx.recipient = manager) :
    lowerWord (Lp.callbackWorld W a o) ctx =
        PoolManager.liftWord W (PoolManager.tickSlot (PoolManager.liftBase (Lp.poolKey W t))
          (intW (Lp.position W t).lo.val)) ∧
      upperWord (Lp.callbackWorld W a o) ctx =
        PoolManager.liftWord W (PoolManager.tickSlot (PoolManager.liftBase (Lp.poolKey W t))
          (intW (Lp.position W t).hi.val)) := by
  have cLo : cw ctx 0xa4 = intW (Lp.position W t).lo.val :=
    Lp.modify_cw W t x hcd 0xa4 5 _ (by decide +kernel) rfl
  have cHi : cw ctx 0xc4 = intW (Lp.position W t).hi.val :=
    Lp.modify_cw W t x hcd 0xc4 6 _ (by decide +kernel) rfl
  have lowerAt : lowerSlot ctx = PoolManager.tickSlot (PoolManager.liftBase (Lp.poolKey W t))
      (intW (Lp.position W t).lo.val) := by
    unfold lowerSlot
    rw [cLo, signextend_intW, Lp.modify_poolSlot hcd]
    rfl
  have upperAt : upperSlot ctx = PoolManager.tickSlot (PoolManager.liftBase (Lp.poolKey W t))
      (intW (Lp.position W t).hi.val) := by
    unfold upperSlot
    rw [cHi, signextend_intW, Lp.modify_poolSlot hcd]
    rfl
  have slotsDiffer : upperSlot ctx ≠ lowerSlot ctx := by
    rw [upperAt, lowerAt]
    exact ne_of_nodup apart.records 7 4 rfl rfl (by decide)
  refine ⟨?_, ?_⟩
  · unfold lowerWord
    rw [lowerAt, Lp.sget_callbackWorld W a hrec _ o]
  · unfold upperWord worldLower
    rw [sget_sstoreWorld_ne _ _ slotsDiffer, upperAt, Lp.sget_callbackWorld W a hrec _ o]

/-- **The two tick updates' tests, from the books.** For a token whose position the books hold
with liquidity, an amount `0 < x` at most that liquidity, and the two ticks' records at distinct
words: each tick's gross liquidity covers the amount and is not zero, each tick's new net
liquidity is an `int128`, and the delta is negative. -/
theorem Lp.tickFacts_of_booked {W : World} {a o : Address} {t : U256} {x : Nat}
    {ctx : CallContext} (booked : PositionBooked W (Lp.positionFor W t o)) (hx : 0 < x)
    (part : x ≤ positionLiquidity W (Lp.positionFor W t o)) (apart : Lp.WordsApart W t o)
    (hcd : ctx.calldata = Lp.modifyCalldata W t x) (hrec : ctx.recipient = manager) :
    TickFacts (Lp.callbackWorld W a o) ctx := by
  have liq : x ≤ positionLiquidity W (Lp.positionFor W t o) := part
  obtain ⟨lowerCovers, lowerLt⟩ := booked.lowerGross
  obtain ⟨upperCovers, upperLt⟩ := booked.upperGross
  obtain ⟨lowerNetLo, lowerNetHi⟩ := booked.lowerNet
  obtain ⟨upperNetLo, upperNetHi⟩ := booked.upperNet
  have small : x ≤ 2 ^ 127 := by omega
  obtain ⟨negInt, -, negExt⟩ := negWord_facts hx small
  have negIn : Blanc.CL.InI 128 (intW (-(x : Int))).toInt := by
    unfold Blanc.CL.InI
    rw [show (128 : Nat) - 1 = 127 from rfl, negInt]
    constructor <;> omega
  have cD : cw ctx 0xe4 = intW (-(x : Int)) :=
    Lp.modify_cw W t x hcd 0xe4 7 _ (by decide +kernel) rfl
  have delta3 : U256.signextend 0xf (U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4))) =
      intW (-(x : Int)) := by rw [cD, negExt, negExt, negExt]
  have delta2 : U256.signextend 0xf (U256.signextend 0xf (cw ctx 0xe4)) = intW (-(x : Int)) := by
    rw [cD, negExt, negExt]
  obtain ⟨lowerIs, upperIs⟩ := Lp.tickWords_callback (a := a) apart hcd hrec
  obtain ⟨lowerGrossIs, lowerNetIs⟩ :=
    tickInfo_halves W (Lp.poolKey W t) (Lp.position W t).lo
  obtain ⟨upperGrossIs, upperNetIs⟩ :=
    tickInfo_halves W (Lp.poolKey W t) (Lp.position W t).hi
  have key : (Lp.positionFor W t o).key = Lp.poolKey W t := rfl
  rw [key] at lowerCovers lowerLt lowerNetLo lowerNetHi upperCovers upperLt upperNetLo upperNetHi
  rw [lowerGrossIs] at lowerCovers lowerLt lowerNetLo lowerNetHi
  rw [lowerNetIs] at lowerNetLo lowerNetHi
  rw [upperGrossIs] at upperCovers upperLt upperNetLo upperNetHi
  rw [upperNetIs] at upperNetLo upperNetHi
  rw [← lowerIs] at lowerCovers lowerLt lowerNetLo lowerNetHi
  rw [← upperIs] at upperCovers upperLt upperNetLo upperNetHi
  -- The lower tick.
  have lowerSum : (lowerGross (Lp.callbackWorld W a o) ctx).toNat =
      (lowerWord (Lp.callbackWorld W a o) ctx).toNat % 2 ^ 128 - x := by
    unfold lowerGross
    rw [delta3]
    exact grossLess_toNat hx small (by omega)
  obtain ⟨lowerHalf, lowerHalfIn⟩ := toInt_highHalf (lowerWord (Lp.callbackWorld W a o) ctx)
  have lowerNew : (lowerNet (Lp.callbackWorld W a o) ctx).toInt =
      ((lowerWord (Lp.callbackWorld W a o) ctx).arithmeticShiftRight 128).toInt - (x : Int) := by
    unfold lowerNet
    rw [delta3, Proof.toInt_add_small (by rw [lowerHalf]; exact lowerHalfIn) negIn, lowerHalf,
      negInt]
    omega
  have lowerNewIn : Blanc.CL.InI 128 (lowerNet (Lp.callbackWorld W a o) ctx).toInt := by
    unfold Blanc.CL.InI
    rw [show (128 : Nat) - 1 = 127 from rfl, lowerNew]
    constructor <;> omega
  -- The upper tick.
  have upperSum : (upperGross (Lp.callbackWorld W a o) ctx).toNat =
      (upperWord (Lp.callbackWorld W a o) ctx).toNat % 2 ^ 128 - x := by
    unfold upperGross
    rw [delta3]
    exact grossLess_toNat hx small (by omega)
  obtain ⟨upperHalf, upperHalfIn⟩ := toInt_highHalf (upperWord (Lp.callbackWorld W a o) ctx)
  have upperNew : (upperNet (Lp.callbackWorld W a o) ctx).toInt =
      ((upperWord (Lp.callbackWorld W a o) ctx).arithmeticShiftRight 128).toInt + (x : Int) := by
    unfold upperNet
    rw [delta2, WordBits.U256.toInt_sub, upperHalf, negInt]
    obtain ⟨i1, i2⟩ := upperHalfIn
    rw [show (128 : Nat) - 1 = 127 from rfl] at i1 i2
    rw [PoolManager.bmod_eq_self (k := 256) (by decide) (by norm_num only; omega)
      (by norm_num only; omega)]
    omega
  have upperNewIn : Blanc.CL.InI 128 (upperNet (Lp.callbackWorld W a o) ctx).toInt := by
    unfold Blanc.CL.InI
    rw [show (128 : Nat) - 1 = 127 from rfl, upperNew]
    constructor <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [delta2]
    intro zero
    rw [zero] at negInt
    have z : (0 : U256).toInt = 0 := by decide
    omega
  · rw [show U256.toNat 0x80 = 128 from rfl]
    exact shiftRight_eq_zero_of_lt (by rw [lowerSum]; omega)
  · rw [U256.eqCheck_eq_zero_iff]
    intro zero
    have hn := congrArg U256.toNat zero
    rw [toNat_and_low128, show (0 : U256).toNat = 0 from rfl] at hn
    omega
  · unfold lowerNetOut
    rw [(int128_window lowerNewIn).1, (int128_window lowerNewIn).2]
    decide
  · rw [show U256.toNat 0x80 = 128 from rfl]
    exact shiftRight_eq_zero_of_lt (by rw [upperSum]; omega)
  · rw [U256.eqCheck_eq_zero_iff]
    intro zero
    have hn := congrArg U256.toNat zero
    rw [toNat_and_low128, show (0 : U256).toNat = 0 from rfl] at hn
    omega
  · unfold upperNetOut
    rw [(int128_window upperNewIn).1, (int128_window upperNewIn).2]
    decide
  · rw [delta2, U256.eqCheck_eq_zero_iff]
    refine U256.sltCheck_ne_zero_iff.mpr ?_
    rw [negInt, show (0x0 : U256).toInt = 0 from by decide]
    omega

/-- **Both ticks of the range are multiples of the spacing**, as the flip test reads the two
words: the signed remainder of each tick's word by the spacing's is zero. -/
theorem Lp.modify_aligned {W : World} {o : Address} {t : U256} {x : Nat} {ctx : CallContext}
    (booked : PositionBooked W (Lp.positionFor W t o))
    (hcd : ctx.calldata = Lp.modifyCalldata W t x) :
    (U256.signextend 2 (U256.signextend 2 (cw ctx 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0 ∧
      (U256.signextend 2 (U256.signextend 2 (cw ctx 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw ctx 0x64)))) = 0 := by
  have cLo : cw ctx 0xa4 = intW (Lp.position W t).lo.val :=
    Lp.modify_cw W t x hcd 0xa4 5 _ (by decide +kernel) rfl
  have cHi : cw ctx 0xc4 = intW (Lp.position W t).hi.val :=
    Lp.modify_cw W t x hcd 0xc4 6 _ (by decide +kernel) rfl
  have cSp : cw ctx 0x64 = intW (Lp.poolKey W t).tickSpacing.val :=
    Lp.modify_cw W t x hcd 0x64 3 _ (by decide +kernel) rfl
  have spacing : 1 ≤ (Lp.poolKey W t).tickSpacing.val := booked.spacing
  have lower : (Lp.position W t).lo.val % (Lp.poolKey W t).tickSpacing.val = 0 :=
    booked.lowerAligned
  have upper : (Lp.position W t).hi.val % (Lp.poolKey W t).tickSpacing.val = 0 :=
    booked.upperAligned
  have rem : ∀ tk : TickIndex, tk.val % (Lp.poolKey W t).tickSpacing.val = 0 →
      (intW tk.val).smod (intW (Lp.poolKey W t).tickSpacing.val) = 0 := by
    intro tk aligned
    apply WordBits.U256.toInt_inj
    rw [U256.toInt_smod, toInt_intW_tick, toInt_intW_tick, ite_eq_right (by omega),
      Int.tmod_eq_zero_of_dvd (Int.dvd_of_emod_eq_zero aligned)]
    rfl
  rw [cLo, cHi, cSp, signextend_intW, signextend_intW, signextend_intW, signextend_intW,
    signextend_intW, signextend_intW, signextend_intW]
  exact ⟨rem _ lower, rem _ upper⟩

/-! ### The transient words -/

/-- A transient write leaves every other word of the account written. -/
theorem getD_setStorageValue_other (τ : TransientStorage) (a : Address) {k s : U256}
    (h : s ≠ k) (v : U256) :
    ((τ.setStorageValue a k v).getD a .empty).get s = (τ.getD a .empty).get s := by
  unfold TransientStorage.setStorageValue
  rw [Std.TreeMap.getD_eq_getD_getElem?, TransientStorage.getElem?_set, ite_eq_left rfl]
  split
  · rename_i he
    have hs := Storage.get_set_ne (Std.TreeMap.getD τ a Storage.empty) (Ne.symm h) v
    rw [Std.TreeMap.eq_empty_iff_isEmpty.mpr he] at hs
    exact hs
  · exact Storage.get_set_ne _ (Ne.symm h) v

/-- **The manager's transient words where the callback is entered** are those where the withdrawal
starts, but for the lock flag. -/
theorem Lp.tget_callbackWorld {ctx : CallContext} (W : World) (a : Address) {o : Address} (separate : o ≠ manager)
    (hrec : ctx.recipient = manager) {k : U256} (hk : k ≠ PoolManager.GasUnlock.unlockKey) :
    tget (Lp.callbackWorld W a o) ctx k = (W.transientStorage.getD manager .empty).get k := by
  unfold tget Lp.callbackWorld Lp.unlockedWorld tstoreWorld
  rw [hrec]
  dsimp only
  rw [getD_setStorageValue_other _ _ hk,
    TransientStorage.getD_setStorageValue_ne _ separate]

/-- A tracked delta's slot, as a word, is neither the delta count's slot nor the lock flag's. -/
theorem deltaWord_ne_constants {S : List Bytes} (apart : Proof.PreApart (S ++ constantPres))
    {target cur : Address} (tracked : deltaPre target cur ∈ S) :
    Nat.toU256 (hashSlot (deltaPre target cur) 0) ≠ PoolManager.countSlotU256 ∧
      Nat.toU256 (hashSlot (deltaPre target cur) 0) ≠ PoolManager.GasUnlock.unlockKey := by
  constructor
  · rw [PoolManager.countSlotU256_eq]
    intro he
    have h := congrArg U256.toNat he
    rw [U256.toNat_toU256_of_lt (Proof.hashSlot_lt _ _),
      U256.toNat_toU256_of_lt (show countSlot < 2 ^ 256 from Nat.mod_lt _ (by decide))] at h
    exact Proof.deltaSlot_ne_constantSlot apart tracked (s := "NonzeroDeltaCount") (by decide)
      Proof.slotOffsets_max_mem h
  · rw [unlockKey_word, PoolManager.unlockedSlotU256_eq]
    intro he
    have h := congrArg U256.toNat he
    rw [U256.toNat_toU256_of_lt (Proof.hashSlot_lt _ _),
      U256.toNat_toU256_of_lt (show unlockedSlot < 2 ^ 256 from Nat.mod_lt _ (by decide))] at h
    exact Proof.deltaSlot_ne_constantSlot apart tracked (s := "Unlocked") (by decide)
      Proof.slotOffsets_max_mem h

/-- **A tracked delta's word is clear where the callback is entered**, when the withdrawal starts
in a locked world that carries the lock facts. -/
theorem Lp.callbackWorld_delta_clear {S : List Bytes} {W : World} {a o : Address}
    {ctx : CallContext} (separate : o ≠ manager) (facts : Headline.LockFactsOn S W) (locked : Locked W)
    (apart : Proof.PreApart (S ++ constantPres)) (hrec : ctx.recipient = manager)
    {target cur : Address} (tracked : deltaPre target cur ∈ S) :
    tget (Lp.callbackWorld W a o) ctx (Nat.toU256 (hashSlot (deltaPre target cur) 0)) = 0 := by
  rw [Lp.tget_callbackWorld W a separate hrec (deltaWord_ne_constants apart tracked).2]
  apply U256.toNat_inj
  exact facts.delta_word_zero locked tracked

/-- **The delta count is zero where the callback is entered**, when the withdrawal starts in a
locked world that carries the lock facts. -/
theorem Lp.callbackWorld_count_clear {S : List Bytes} {W : World} {a o : Address}
    {ctx : CallContext} (separate : o ≠ manager) (facts : Headline.LockFactsOn S W) (locked : Locked W)
    (hrec : ctx.recipient = manager) :
    tget (Lp.callbackWorld W a o) ctx PoolManager.countSlotU256 = 0 := by
  rw [Lp.tget_callbackWorld W a separate hrec
    (by decide +kernel : PoolManager.countSlotU256 ≠ PoolManager.GasUnlock.unlockKey),
    PoolManager.countSlotU256_eq]
  apply U256.toNat_inj
  exact facts.count_zero locked

/-! ### The two slots TAKE_PAIR reads -/

/-- **The slot TAKE_PAIR reads for a currency of the pool** belongs to the owner
running the callback. Its call data holds the pool's two currencies. -/
theorem Lp.takeKey_eq {W : World} {t : U256} {x min0 min1 : Nat} {recipient : Address}
    {o : Address} {site : Frame.Running} (siteRec : site.context.recipient = o)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient) :
    currencyDeltaKey site.context (cw site.context 0x224) =
        Nat.toU256 (hashSlot (deltaPre o (Lp.poolKey W t).currency0) 0) ∧
      currencyDeltaKey site.context (cw site.context 0x244) =
        Nat.toU256 (hashSlot (deltaPre o (Lp.poolKey W t).currency1) 0) := by
  have word0 : cw site.context 0x224 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_wordWith t x min0 min1 _ _ recipient 0x224 17 _ (by decide +kernel) rfl
  have word1 : cw site.context 0x244 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_wordWith t x min0 min1 _ _ recipient 0x244 18 _ (by decide +kernel) rfl
  have key : ∀ c : Address, currencyDeltaKey site.context c.toU256 =
      Nat.toU256 (hashSlot (deltaPre o c) 0) := by
    intro c
    have h : currencyDeltaKey site.context c.toU256 =
        PoolManager.deltaSlotU256 site.context.recipient.toU256 (c.toU256.and addrMask) :=
      (takePair_debitSlot site.context c.toU256).symm
    rw [h, and_mask160_addr, siteRec]
    exact Proof.deltaSlotU256_eq o c
  rw [word0, word1]
  exact ⟨key _, key _⟩

/-- **The two delta slots of an account in two currencies of a pool in order** differ, and
neither is the delta count's slot. -/
theorem Lp.takeKeys_apart {S : List Bytes} (apart : Proof.PreApart (S ++ constantPres))
    {target c0 c1 : Address} (tracked0 : deltaPre target c0 ∈ S) (tracked1 : deltaPre target c1 ∈ S)
    (distinct : c0 ≠ c1) :
    Nat.toU256 (hashSlot (deltaPre target c0) 0) ≠ Nat.toU256 (hashSlot (deltaPre target c1) 0) ∧
      Nat.toU256 (hashSlot (deltaPre target c0) 0) ≠ PoolManager.countSlotU256 ∧
      Nat.toU256 (hashSlot (deltaPre target c1) 0) ≠ PoolManager.countSlotU256 := by
  refine ⟨?_, (deltaWord_ne_constants apart tracked0).1, (deltaWord_ne_constants apart tracked1).1⟩
  intro he
  have h := congrArg U256.toNat he
  rw [U256.toNat_toU256_of_lt (Proof.hashSlot_lt _ _),
    U256.toNat_toU256_of_lt (Proof.hashSlot_lt _ _)] at h
  refine Proof.hashSlot_ne_of_preApart apart (List.mem_append_left _ tracked0)
    (List.mem_append_left _ tracked1) (Proof.mem_slotOffsets (by decide))
    (Proof.mem_slotOffsets (by decide)) (Or.inl fun same => distinct ?_) h
  exact congrArg Prod.snd
    (Headline.deltaPre_pair_injective (a₁ := (target, c0)) (a₂ := (target, c1)) same)

end Blanc.V4
