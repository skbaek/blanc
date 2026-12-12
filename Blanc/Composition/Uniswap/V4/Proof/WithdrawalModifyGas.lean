import Blanc.Chain.AddrWords
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallList
import Blanc.Composition.Uniswap.V4.Proof.F8OwnerUnlock
import Blanc.Composition.Lift.UniswapV4.PositionManager.GasCallbackContinue
import Blanc.Lift.UniswapV4.PoolManager.GasModifyHead
import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicks
import Blanc.Lift.UniswapV4.PoolManager.CodeBridge

/-!
# W12: the manager's `modifyLiquidity` frame of a withdrawal, walked to the tick flags

The fourth frame of a withdrawal: the manager entered by the position manager with the call data
`Lp.modifyCalldata W t x` (what `Lp.callback_opens_modify`'s child carries), on the world
that frame is entered from. This module connects that frame to the bounded gas walk of the
deployed bytes (`PoolManager.GasModify`):

* `Lp.modify_req`: the frame is what the walk reads (`GasModify.Req`), from the call data read as
  fields (`Lp.modifyCalldata_eq`): the selector, the 356 bytes, and the empty hook data.
* `Lp.modify_cw`: each word the walk reads of the call data is a field of the token's pool key
  and range (`modifyWords`).
* `Lp.modify_facts`: the head's sixteen tests pass (`GasModify.Facts`), from the call data's
  shape, the world the callback is entered from, `Lp.NoRemovalHook`, and five facts of the
  pre-state that F5's premises do not state (`Lp.ModifyOwed`).
* `Lp.modify_reaches_tick_flags`: such a frame, fresh, with at least `53692` gas, whose tests
  pass (`GasModify.Facts`, and `GasModify.TickFacts` for an amount that is not zero), reaches pc
  `0x1c5e` (the test of the lower tick's flip flag, after both ticks' first words are written)
  with at least `g − 53692` gas left, in the world `GasModify.worldTicks`. `Lp.modify_head` is
  the same to pc `0x1659`, with `4513`, for any amount.

The tests of the two tick updates (`GasModify.TickFacts`: each tick's gross liquidity covers the
amount and its new net liquidity is an `int128`) are hypotheses here, stated over the frame's own
words; they need invariants of the manager's books that F5's premises do not state.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PoolManager (intW)
open Blanc.Lift.UniswapV4.PoolManager.GasModify

/-! ### The call data's words -/

/-- **The eleven words of `modifyLiquidity`'s call data after its selector**: the key's five
fields, the two ticks, the liquidity delta, the salt, and the hook data's offset and length. -/
def modifyWords (k : PoolKey) (lo hi : TickIndex) (delta : Int) (salt : U256) : List U256 :=
  [k.currency0.toU256, k.currency1.toU256, Nat.toU256 k.fee, intW k.tickSpacing.val,
    k.hooks.toU256, intW lo.val, intW hi.val, intW delta, salt, 0x140, 0x0]

/-- The call data is the selector followed by its eleven words. -/
theorem modifyLiquidityCalldata_words (k : PoolKey) (lo hi : TickIndex) (delta : Int)
    (salt : U256) :
    modifyLiquidityCalldata k lo hi delta salt =
      [0x5a, 0x6b, 0xcf, 0xda] ++ wordsBytes (modifyWords k lo hi delta salt) := by
  unfold modifyLiquidityCalldata modifyWords
  rw [show (wordOf selModifyLiquidity).drop 28 = [0x5a, 0x6b, 0xcf, 0xda] from by decide +kernel]
  simp only [wordsBytes, List.append_assoc, List.append_nil]
  rfl

/-- A word of the withdrawal's `modifyLiquidity` call data, as the walk reads it. -/
theorem Lp.modify_cw {ctx : CallContext} (W : World) (t : U256) (x : Nat)
    (hcd : ctx.calldata = Lp.modifyCalldata W t x) (o : U256) (k : Nat) (w : U256)
    (ho : o.toNat = 4 + 32 * k)
    (hk : (modifyWords (Lp.poolKey W t) (Lp.position W t).lo (Lp.position W t).hi (-(x : Int))
      t)[k]? = some w) : cw ctx o = w := by
  unfold cw
  rw [hcd, Lp.modifyCalldata_eq, modifyLiquidityCalldata_words, ho]
  exact wordsBytes_word [0x5a, 0x6b, 0xcf, 0xda] _ k w hk

/-! ### The selector -/

/-- A word whose first four bytes are `b0 … b3`, shifted right by 224 bits, is those bytes. -/
theorem shr224_of_bytes (w : U256) (b0 b1 b2 b3 : UInt8) (h0 : w.toBytes.getD 0 0 = b0)
    (h1 : w.toBytes.getD 1 0 = b1) (h2 : w.toBytes.getD 2 0 = b2) (h3 : w.toBytes.getD 3 0 = b3) :
    w >>> 224 =
      Nat.toU256 (b0.toNat * 2 ^ 24 + b1.toNat * 2 ^ 16 + b2.toNat * 2 ^ 8 + b3.toNat) := by
  have hw := U256.toNat_lt w
  have e0 := U256.toNat_getD_toBytes w 0
  have e1 := U256.toNat_getD_toBytes w 1
  have e2 := U256.toNat_getD_toBytes w 2
  have e3 := U256.toNat_getD_toBytes w 3
  rw [h0] at e0
  rw [h1] at e1
  rw [h2] at e2
  rw [h3] at e3
  norm_num only [ite_true, Nat.shiftRight_eq_div_pow] at e0 e1 e2 e3
  apply U256.toNat_inj
  rw [U256.toNat_shiftRight, Nat.shiftRight_eq_div_pow, U256.toNat_toU256_of_lt (by omega)]
  omega

/-- The selector of call data that starts with four bytes and at least 28 more. -/
theorem selector_of_cons4 (s0 s1 s2 s3 : UInt8) (X : Bytes) :
    Bytes.toU256 ((s0 :: s1 :: s2 :: s3 :: X).sliceD 0 32 0) >>> 224 =
      Nat.toU256 (s0.toNat * 2 ^ 24 + s1.toNat * 2 ^ 16 + s2.toNat * 2 ^ 8 + s3.toNat) := by
  have hb := Bytes.toBytes_toU256 ((s0 :: s1 :: s2 :: s3 :: X).sliceD 0 32 0)
    (sliceD_length _ 0 32)
  refine shr224_of_bytes _ s0 s1 s2 s3 ?_ ?_ ?_ ?_ <;> rw [hb] <;> rfl

/-- The selector the walk reads off call data that starts with `modifyLiquidity`'s four bytes. -/
theorem modify_selector (X : Bytes) :
    Bytes.toU256 (([0x5a, 0x6b, 0xcf, 0xda] ++ X).sliceD (U256.toNat 0x0) 32 0) >>>
      U256.toNat 0xe0 = 0x5a6bcfda := by
  rw [show U256.toNat 0x0 = 0 from by decide +kernel,
    show U256.toNat 0xe0 = 224 from by decide +kernel]
  exact (selector_of_cons4 0x5a 0x6b 0xcf 0xda X).trans (by decide +kernel)

/-! ### The frame is what the walk reads -/

/-- **The withdrawal's `modifyLiquidity` call data is what the walk reads** (`GasModify.Req`): a
frame of the manager's code as the manager, under a covered fork, not static, with no value,
whose call data is `Lp.modifyCalldata W t x`. -/
theorem Lp.modify_req {ctx : CallContext} (W : World) (t : U256) (x : Nat)
    (hcode : ctx.code = managerCode) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.modifyCalldata W t x) (hvalue : ctx.value = 0)
    (hstatic : ctx.isStatic = false) (hrec : ctx.recipient = manager) : Req ctx := by
  have hsize : ctx.calldata.length = 356 := by
    rw [hcd, Lp.modifyCalldata_eq, modifyLiquidityCalldata_words, List.length_append,
      wordsBytes_length]
    unfold modifyWords
    simp only [List.length_cons, List.length_nil]
  have hsel : cw ctx 0x0 >>> U256.toNat 0xe0 = 0x5a6bcfda := by
    unfold cw
    rw [hcd, Lp.modifyCalldata_eq, modifyLiquidityCalldata_words]
    exact modify_selector _
  have hself : ctx.recipient.toU256 = 0x4444c5dc75cb358380d2e3de08a90 := by
    rw [hrec]
    decide +kernel
  exact ⟨hcode.trans PoolManager.code_eq_managerCode.symm, managerForks_walkRules hfork, hsize, hsel,
    Lp.modify_cw W t x hcd 0x124 9 _ rfl rfl,
    Lp.modify_cw W t x hcd 0x144 10 _ rfl rfl, hvalue, hstatic, hself⟩

/-! ### The head's tests, from the call data's shape and F5's premises -/

/-- A word minus itself. -/
theorem sub_self_word (x : U256) : x - x = 0x0 := WordBits.U256.sub_eq_zero_iff'.mpr rfl

/-- An `int24`'s word is its own sign extension from three bytes. -/
theorem signextend_intW (t : TickIndex) : U256.signextend 0x2 (intW t.val) = intW t.val := by
  rw [← PoolManager.intW_tickOf, PoolManager.tickOf_intW]

/-- A `uint24`'s word is unchanged by the 24-bit mask. -/
theorem and_mask24_fee (f : UInt24) : U256.and (Nat.toU256 f) 0xffffff = Nat.toU256 f := by
  apply U256.toNat_inj
  have hf : (f : Nat) < 2 ^ 256 := Nat.lt_of_lt_of_le f.isLt (by decide)
  rw [U256.toNat_and, U256.toNat_toU256_of_lt hf,
    show (0xffffff : U256).toNat = 2 ^ 24 - 1 from rfl,
    Nat.and_two_pow_sub_one_of_lt_two_pow f.isLt]

/-- The signed reading of the word of a signed value in range. -/
theorem toInt_intW {z : Int} (h1 : -2 ^ 255 ≤ z) (h2 : z < 2 ^ 255) : (intW z).toInt = z := by
  have h := Blanc.CL.wrapU_emod 256 z
  unfold U256.toInt
  rw [PoolManager.intW_toNat]
  split <;> omega

/-- An `int24` is in range of a word's signed reading. -/
theorem toInt_intW_tick (t : TickIndex) : (intW t.val).toInt = t.val := by
  have ht := t.property
  unfold Blanc.CL.InI at ht
  exact toInt_intW (by omega) (by omega)

/-- An `int128`'s word is its own sign extension from sixteen bytes. -/
theorem signextend_intW128 {z : Int} (h1 : -2 ^ 127 ≤ z) (h2 : z < 2 ^ 127) :
    U256.signextend 0xf (intW z) = intW z := by
  apply WordBits.U256.toInt_inj
  have h := Blanc.CL.wrapU_emod 256 z
  rw [U256.toInt_signextend, toInt_intW (by omega) (by omega), PoolManager.intW_toNat,
    show 2 ^ (8 * (Min.min (U256.toNat 0xf) 31 + 1)) = 2 ^ 128 from by decide +kernel]
  unfold Int.bmod
  dsimp only
  split <;> omega

/-- A hook's address whose permission bit 9 is clear has no bit `0x200`. -/
theorem and_flag9_of_not_hookHas {h : Address} (hh : hookHas h 9 = false) :
    U256.and h.toU256 0x200 = 0x0 := by
  apply U256.toNat_inj
  rw [U256.toNat_and, show (0x200 : U256).toNat = 2 ^ 9 from rfl,
    show (0x0 : U256).toNat = 0 from rfl]
  have hb : h.toU256.toNat.testBit 9 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    unfold hookHas bits at hh
    rw [addressWord_toNat]
    exact hh
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases h9 : 9 = i
  · subst h9
    rw [hb, Bool.false_and]
  · rw [decide_eq_false h9, Bool.and_false]

/-- **What the head's tests need of the pre-state beyond F5's premises**: the pool the token
names is initialized (the price word the walk reads is not zero); the amount is at most `2^127`
(its negation is an `int128`); and the token's range is ordered and inside the tick bounds. Each
is a consequence of an invariant of the two contracts' books (a position that holds liquidity was
accepted by `modifyLiquidity`), owed to the walk's caller. -/
structure Lp.ModifyOwed (W : World) (a : Address) (t : U256) (x : Nat) (ctx : CallContext)
    (o : Address := Posm.addr) : Prop where
  initialized : U256.eqCheck (priceWord (Lp.callbackWorld W a o) ctx) 0 = 0x0
  small : x ≤ 2 ^ 127
  ordered : (Lp.position W t).lo.val < (Lp.position W t).hi.val
  loMin : -887272 ≤ (Lp.position W t).lo.val
  hiMax : (Lp.position W t).hi.val ≤ 887272

/-- The position manager has the before-removal bit set in its address.
A pool that never calls the before-removal hook has a different hook address. -/
theorem Lp.NoRemovalHook.caller_ne {k : PoolKey} {caller : Address}
    (quiet : Lp.NoRemovalHook k) (atPosm : caller = Posm.addr) : caller ≠ k.hooks := by
  intro same
  have off := quiet.1
  rw [← same, atPosm] at off
  exact absurd off (by decide +kernel)

/-- **The head's tests pass** (`GasModify.Facts`) for the withdrawal's `modifyLiquidity` frame:
from the call data read as fields (the seven width tests, the delta's sign), the world the
callback is entered from (the manager's lock flag is `1`), the pool's hook having no removal-time
callback (`Lp.NoRemovalHook`: the caller is distinct from the hook, and the hook's
address does not ask for `beforeRemoveLiquidity`), and what is owed (`Lp.ModifyOwed`). -/
theorem Lp.modify_facts {ctx : CallContext} (W : World) (a : Address) (t : U256) (x : Nat)
    (hcd : ctx.calldata = Lp.modifyCalldata W t x) (apart : ctx.caller ≠ (Lp.poolKey W t).hooks)
    (hrec : ctx.recipient = manager) (hquiet : Lp.NoRemovalHook (Lp.poolKey W t))
    {o : Address} (O : Lp.ModifyOwed W a t x ctx o) : Facts (Lp.callbackWorld W a o) ctx := by
  have w0 := Lp.modify_cw W t x hcd 0x4 0 _ (by decide +kernel) rfl
  have w1 := Lp.modify_cw W t x hcd 0x24 1 _ (by decide +kernel) rfl
  have w2 := Lp.modify_cw W t x hcd 0x44 2 _ (by decide +kernel) rfl
  have w3 := Lp.modify_cw W t x hcd 0x64 3 _ (by decide +kernel) rfl
  have w4 := Lp.modify_cw W t x hcd 0x84 4 _ (by decide +kernel) rfl
  have w5 := Lp.modify_cw W t x hcd 0xa4 5 _ (by decide +kernel) rfl
  have w6 := Lp.modify_cw W t x hcd 0xc4 6 _ (by decide +kernel) rfl
  have w7 := Lp.modify_cw W t x hcd 0xe4 7 _ (by decide +kernel) rfl
  have hx1 : -2 ^ 127 ≤ (-(x : Int)) := by have := O.small; omega
  have hx2 : (-(x : Int)) < 2 ^ 127 := by omega
  have hlo := toInt_intW_tick (Lp.position W t).lo
  have hhi := toInt_intW_tick (Lp.position W t).hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, O.initialized, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [w0, and_mask160_addr]
    exact sub_self_word _
  · rw [w1, and_mask160_addr]
    exact sub_self_word _
  · rw [w2, and_mask24_fee]
    exact sub_self_word _
  · rw [w3, signextend_intW]
    exact sub_self_word _
  · rw [w4, and_mask160_addr]
    exact sub_self_word _
  · rw [w5, signextend_intW]
    exact sub_self_word _
  · rw [w6, signextend_intW]
    exact sub_self_word _
  · have h1 : tget (Lp.callbackWorld W a o) ctx
        0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23 = 0x1 := by
      unfold tget
      rw [hrec]
      exact getD_setStorageValue_self _ _ _ _
    rw [h1]
    decide +kernel
  · rw [w4, and_mask160_addr]
    intro h
    exact apart (Address.toU256_inj (WordBits.U256.sub_eq_zero_iff'.mp h))
  · rw [w7, WordBits.sgtCheck_eq, toInt_intW (by omega) (by omega),
      show (0x0 : U256).toInt = 0 from rfl, ite_eq_right (by omega)]
  · rw [w4, and_flag9_of_not_hookHas hquiet.1]
    decide +kernel
  · rw [w7, signextend_intW128 hx1 hx2]
    exact sub_self_word _
  · rw [w5, w6, signextend_intW, signextend_intW, WordBits.sltCheck_eq, hlo, hhi,
      ite_eq_left O.ordered]
    decide +kernel
  · rw [w5, signextend_intW, WordBits.sltCheck_eq, hlo,
      show (0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff27618 : U256).toInt =
        -887272 from by decide +kernel, ite_eq_right (by have := O.loMin; omega)]
  · rw [w6, signextend_intW, WordBits.sgtCheck_eq, hhi,
      show (0xd89e8 : U256).toInt = 887272 from by decide +kernel,
      ite_eq_right (by have := O.hiMax; omega)]

/-! ### The frame, walked -/

/-- **The manager's `modifyLiquidity` reaches the test of the liquidity delta** (pc `0x1659`): a
fresh frame that is what the walk reads, whose tests pass in its world `W'`, with at least `4513`
gas, reaches pc `0x1659` in the same world with at least `g − 4513` gas left. -/
theorem Lp.modify_head {ctx : CallContext} {s : Frame.State} {g : Nat} {W' : World}
    (R : Req ctx) (F : Facts W' ctx) (hfresh : Sh W' s [] Memory.empty g 0) (hg : 4513 ≤ g) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x1659 ∧ q.context = ctx ∧
      g - 4513 ≤ q.state.gasLeft ∧ q.state.world = W' :=
  head_walk R F hfresh hg fun s' G' hl _ h =>
    Reach.here ⟨rfl, rfl, by
      show g - 4513 ≤ s'.machine.gasLeft
      rw [h.gas]
      omega, h.world⟩

/-- **The manager's `modifyLiquidity` of a withdrawal reaches the tick flags** (pc `0x1c5e`). A
fresh frame (empty stack and memory, `g` gas) on the world a withdrawal's callback is entered
from (`Lp.callbackWorld W a`), running the manager's code as the manager, under a covered fork,
not static, with no value, whose call data is `Lp.modifyCalldata W t x`; the tests of the head
passing (`Facts`) and, the delta being not zero, those of the two tick updates (`TickFacts`); and
`53692 ≤ g`. Then the frame's run reaches pc `0x1c5e` with at least `g − 53692` gas left (its own
code: three storage reads priced cold and two writes priced at `22100`), in the world with both
ticks' first words written (`worldTicks`). -/
theorem Lp.modify_reaches_tick_flags {ctx : CallContext} {s : Frame.State} {g : Nat} {W : World}
    (a : Address) (t : U256) (x : Nat)
    (hcode : ctx.code = managerCode) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.modifyCalldata W t x) (hvalue : ctx.value = 0)
    (hstatic : ctx.isStatic = false) (hrec : ctx.recipient = manager)
    (F : Facts (Lp.callbackWorld W a) ctx) (T : TickFacts (Lp.callbackWorld W a) ctx)
    (hfresh : Sh (Lp.callbackWorld W a) s [] Memory.empty g 0) (hg : 53692 ≤ g) :
    Reach ⟨0, ctx, s⟩ fun q => q.pc = 0x1c5e ∧ q.context = ctx ∧
      g - 53692 ≤ q.state.gasLeft ∧
      q.state.world = worldTicks (Lp.callbackWorld W a) ctx := by
  have R := Lp.modify_req W t x hcode hfork hcd hvalue hstatic hrec
  refine head_walk R F hfresh (by omega) fun s1 G1 l1 _ h1 => ?_
  refine ticks_walk R T h1 (by omega) fun s2 G2 l2 _ h2 => ?_
  exact Reach.here ⟨rfl, rfl, by
    show g - 53692 ≤ s2.machine.gasLeft
    rw [h2.gas]
    omega, h2.world⟩

open Blanc.Lift.UniswapV4.PositionManager.GasToCall (managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback
  (modifyChild currencyDeltaKey takePairRecipient takePairCredit TakePairStage
    TakePairTransferWithPostedWorld)

/-- Minimum input `m` such that `n ≤ except64th m`. -/
abbrev inv64 := PositionManager.GasCallback.inv64

theorem le_except64th_inv64 (n : Nat) : n ≤ except64th (inv64 n) :=
  PositionManager.GasCallback.le_except64th_inv64 n

/-- Statement-independent outer gas floor for a withdrawal with external transfer budgets
`g0`, `g1` and (when `hasSub = true`) subscriber budget `gs`. -/
def Lp.withdrawGasFloor (hasSub : Bool) (g0 g1 gs : Nat) : Nat :=
  let takePair := 650 + PositionManager.GasCallback.takePairBodyGas g0 g1
  let postModify :=
    if hasSub then 7962 + max (inv64 gs) (gs + 559 + takePair)
    else 841 + takePair
  4258 + inv64 (3690 + inv64 (387136 + postModify))

theorem Lp.withdrawGasFloor_bounds {hasSub : Bool} {g0 g1 gs G : Nat}
    (hgas : Lp.withdrawGasFloor hasSub g0 g1 gs ≤ G) :
    let takePair := 650 + PositionManager.GasCallback.takePairBodyGas g0 g1
    let postModify :=
      if hasSub then 7962 + max (inv64 gs) (gs + 559 + takePair)
      else 841 + takePair
    let floor := except64th (except64th (G - 4258) - 1190)
    64000 ≤ G ∧
    387136 + postModify ≤ floor ∧
    363165 ≤ except64th (floor - 21471) := by
  intro takePair postModify floor
  have htp : 85350 ≤ takePair := by
    dsimp only [takePair]
    unfold PositionManager.GasCallback.takePairBodyGas
      PositionManager.GasCallback.takePairSecondGas
      PositionManager.GasCallback.takePairArmGas PositionManager.GasCallback.inv64
    omega
  have hpm : 86191 ≤ postModify := by
    dsimp only [postModify]
    cases hasSub <;> simp only [↓reduceIte, Bool.false_eq_true] <;> omega
  have hwf : 4258 + inv64 (3690 + inv64 (387136 + postModify)) ≤ G := hgas
  have hG64 : 64000 ≤ G := by
    unfold inv64 PositionManager.GasCallback.inv64 at hwf
    omega
  have h1 : 3690 + inv64 (387136 + postModify) ≤ except64th (G - 4258) :=
    (le_except64th_inv64 _).trans (except64th_mono (by omega))
  have h2 : 387136 + postModify ≤ floor :=
    (le_except64th_inv64 _).trans (except64th_mono (by omega))
  have h3 : 363165 ≤ except64th (floor - 21471) := by
    have hsub : 449356 ≤ floor - 21471 := by omega
    have hbase : 363165 ≤ except64th 449356 := by decide
    exact hbase.trans (except64th_mono hsub)
  exact ⟨hG64, h2, h3⟩

/-- **The outer gas floor of an unsubscribed withdrawal, at the modification's need `M` and the
take pair's `takePair`**, the manager's `CALL` of the callback (`1190 = 1090 + 100`) and the
callback's `CALL` of `modifyLiquidity` (`21471 = 21371 + 100`) priced warm: the position manager is
the transaction's recipient, warm from preparation, and the manager is warm from the position
manager's `CALL` of `unlock`. `Lp.withdrawGasFloor false g0 g1 0`, both priced cold, covers this
floor at the costliest branch's `363165` and the uniform take pair
(`Lp.withdrawGasFloorAt_le_false`). -/
def Lp.withdrawGasFloorAt (M takePair : Nat) : Nat :=
  4258 + inv64 (1190 + inv64 (21471 + M + (841 + (650 + takePair))))

theorem Lp.withdrawGasFloorAt_le_false (g0 g1 : Nat) :
    Lp.withdrawGasFloorAt 363165 (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤
      Lp.withdrawGasFloor false g0 g1 0 := by
  unfold Lp.withdrawGasFloorAt Lp.withdrawGasFloor inv64 PositionManager.GasCallback.inv64
  simp only [Bool.false_eq_true, ↓reduceIte]
  omega

/-- What `Lp.withdrawGasFloorAt M takePair` leaves for the callback and the modification child,
for `M` between the priced prefix's costliest (`78567`) and the costliest branch (`363165`), and a take
pair of at least `4280`. -/
theorem Lp.withdrawGasFloorAt_bounds {M takePair G : Nat} (prefixGas : 78567 ≤ M)
    (within : M ≤ 363165) (pair : 4280 ≤ takePair) (hgas : Lp.withdrawGasFloorAt M takePair ≤ G) :
    let floor := except64th (except64th (G - 4258) - 1190)
    64000 ≤ G ∧
    21471 + M + (841 + (650 + takePair)) ≤ floor ∧
    M ≤ except64th (floor - 21471) := by
  intro floor
  have hwf : 4258 + inv64 (1190 + inv64 (21471 + M + (841 + (650 + takePair)))) ≤ G := hgas
  have hG64 : 64000 ≤ G := by
    unfold inv64 PositionManager.GasCallback.inv64 at hwf
    omega
  have h1 : 1190 + inv64 (21471 + M + (841 + (650 + takePair))) ≤ except64th (G - 4258) :=
    (le_except64th_inv64 _).trans (except64th_mono (by omega))
  have h2 : 21471 + M + (841 + (650 + takePair)) ≤ floor :=
    (le_except64th_inv64 _).trans (except64th_mono (by omega))
  have h3 : M ≤ except64th (floor - 21471) := by
    have hsub : M + 1491 + takePair ≤ floor - 21471 := by omega
    have hbase : M ≤ except64th (M + 1491 + takePair) := by
      unfold except64th
      omega
    exact hbase.trans (except64th_mono hsub)
  exact ⟨hG64, h2, h3⟩

/-- **The removal's need within `M`.** For any call from the position owner `o` to the manager
with the token's removal data for `x`, `M` covers the gas needed at `Lp.callbackWorld W a o`.
It lies between the costliest priced prefix (`78567`) and the costliest branch. -/
def Lp.ModifyWithin (W : World) (a : Address) (t : U256) (x M : Nat) (o : Address := Posm.addr) : Prop :=
  78567 ≤ M ∧ M ≤ 363165 ∧ ∀ C : CallContext, C.caller = o → C.recipient = manager →
    C.calldata = Lp.modifyCalldata W t x → negativeModifyBudget (Lp.callbackWorld W a o) C ≤ M

/-- Every removal's need is within the costliest branch's `363165`. -/
theorem Lp.modifyWithin_max (W : World) (a : Address) (t : U256) (x : Nat) (o : Address := Posm.addr) :
    Lp.ModifyWithin W a t x 363165 o :=
  ⟨by decide, by decide, fun C _ _ _ => negativeModifyBudget_le _ C⟩

theorem Lp.takePairBodyGas_ge (g0 g1 : Nat) :
    4280 ≤ PositionManager.GasCallback.takePairBodyGas g0 g1 := by
  unfold PositionManager.GasCallback.takePairBodyGas PositionManager.GasCallback.takePairSecondGas
    PositionManager.GasCallback.takePairArmGas PositionManager.GasCallback.inv64
  omega

/-- **The take of the pair's need, by currency 0 and the send's tariff**: the walk's
`takePairBodyGasAt` for currency 0 `c0` (ether iff it is address zero) with its send charged at
most `T0`, and currency 1 a token. -/
def Lp.pairNeed (c0 : Address) (T0 g0 g1 : Nat) : Nat :=
  PositionManager.GasCallback.takePairBodyGasAt (decide (c0 = 0)) T0 false 36600 g0 g1

theorem Lp.pairNeed_ge (c0 : Address) (T0 g0 g1 : Nat) : 4280 ≤ Lp.pairNeed c0 T0 g0 g1 := by
  unfold Lp.pairNeed PositionManager.GasCallback.takePairBodyGasAt
    PositionManager.GasCallback.takePairArmGasAt PositionManager.GasCallback.inv64
  omega

/-- At the worst tariff the need is at most the uniform take pair's. -/
theorem Lp.pairNeed_le (c0 : Address) (T0 g0 g1 : Nat) :
    Lp.pairNeed c0 T0 g0 g1 ≤ PositionManager.GasCallback.takePairBodyGas g0 g1 :=
  PositionManager.GasCallback.takePairBodyGasAt_le _ _ _ _ _ _

theorem Lp.withdrawGasFloorAt_mono {M P P' : Nat} (h : P ≤ P') :
    Lp.withdrawGasFloorAt M P ≤ Lp.withdrawGasFloorAt M P' := by
  unfold Lp.withdrawGasFloorAt inv64 PositionManager.GasCallback.inv64
  omega

/-- A floor at the uniform take pair covers the floor at any currency and tariff. -/
theorem Lp.withdrawGasFloorAt_pairNeed {M g0 g1 G : Nat} (c0 : Address) (T0 : Nat)
    (h : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G) :
    Lp.withdrawGasFloorAt M (Lp.pairNeed c0 T0 g0 g1) ≤ G :=
  (Lp.withdrawGasFloorAt_mono (Lp.pairNeed_le c0 T0 g0 g1)).trans h

/-- `Lp.withdrawGasFloorAt_bounds` for a need within `M` and a take pair `P` of at least `4280`
(the take pair's need `Lp.pairNeed`, or the uniform one). -/
theorem Lp.ModifyWithin.floor_bounds {W : World} {a o : Address} {t : U256} {x M P G : Nat}
    (within : Lp.ModifyWithin W a t x M o) (hgas : Lp.withdrawGasFloorAt M P ≤ G)
    (pair : 4280 ≤ P := by
      first | with_reducible exact Lp.pairNeed_ge _ _ _ _ | with_reducible exact Lp.takePairBodyGas_ge _ _) :
    let floor := except64th (except64th (G - 4258) - 1190)
    64000 ≤ G ∧
    21471 + M + (841 + (650 + P)) ≤ floor ∧
    M ≤ except64th (floor - 21471) :=
  Lp.withdrawGasFloorAt_bounds within.1 within.2.1 pair hgas

/-- The need of the modification child a callback makes, from `Lp.ModifyWithin`. -/
theorem Lp.ModifyWithin.budget {W : World} {a o : Address} {t : U256} {x M : Nat}
    (within : Lp.ModifyWithin W a t x M o) {child : Frame}
    (caller : child.message.context.caller = o)
    (recipient : child.message.context.recipient = manager)
    (packet : child.message.context.calldata = Lp.modifyCalldata W t x)
    (world : child.checkpoint.world = Lp.callbackWorld W a o) :
    negativeModifyBudget child.checkpoint.world child.message.context ≤ M := by
  rw [world]
  exact within.2.2 _ caller recipient packet

private theorem Lp.modifyChild_gasBounds {ctx : CallContext} {before : World} {s : Frame.State}
    {v : PositionManager.GasCallback.Vals} {acc cbGas G : Nat}
    (hacc : acc ≤ 100) (hlo : cbGas - 21371 ≤ s.machine.gasLeft)
    (hhi : s.machine.gasLeft ≤ cbGas) (hcb : cbGas ≤ G) (hmin : 21471 ≤ cbGas) :
    let child := modifyChild ctx before s v s.machine.gasLeft acc
    cbGas - 21471 ≤ child.checkpoint.gasLeft + child.message.gas ∧
      child.checkpoint.gasLeft + child.message.gas ≤ G := by
  change cbGas - 21471 ≤
    (s.machine.gasLeft - (except64th (s.machine.gasLeft - acc) + acc)) +
      except64th (s.machine.gasLeft - acc) ∧
    (s.machine.gasLeft - (except64th (s.machine.gasLeft - acc) + acc)) +
      except64th (s.machine.gasLeft - acc) ≤ G
  have hle := except64th_le (s.machine.gasLeft - acc)
  omega

/-- **The actual callback of a request frame**: the frame entered at `start` reaches a `CALL`
spawning a frame of one of the two contracts (the `unlock`), which is entered and reaches a `CALL`
spawning `callback`, which is entered at its context with state `state`. The request walks
(`Lp.withdrawalUntil_finishesWithCallbackKeepsTo`, `Lp.withdrawalUntil_tried_opensThenActual`)
hand this to their continuations; with any run of `start`, it places what the callback's run tries
among what that run tries (`Headline.withdrawal_reached_child_run`, twice). -/
def Lp.ActualCallback (start : Frame.Running) (callback : Frame) (state : Frame.State) : Prop :=
  ∃ (atUnlock : Frame.Running) (unlock : Frame) (p : Pending) (pc : Nat)
    (entry atCallback : Frame.Running) (q : Pending) (qc : Nat),
    Nonempty (Frame.Run.Prefix start atUnlock) ∧ step atUnlock = .ok (.spawn unlock p pc) ∧
    Lp.Ours unlock.message.context ∧ enter unlock = .run entry ∧
    Nonempty (Frame.Run.Prefix entry atCallback) ∧ step atCallback = .ok (.spawn callback q qc) ∧
    enter callback = .run ⟨0, callback.message.context, state⟩

/-- The entered request to the manager. The two gas bounds express its share
of the complete withdrawal budget. The owner's lock carries the original sender. -/
structure Lp.OwnerUnlock (f : Frame) (ctx : CallContext) (G : Nat) (W : World)
    (o : Address) (ownerCode : ByteArray) (t : U256) (x min0 min1 : Nat)
    (c0 c1 r : Address) : Prop where
  request : PoolManager.GasUnlock.Req f.message.context
  packet : f.message.context.calldata = Lp.unlockCalldata t x min0 min1 c0 c1 r
  kind : f.message.kind = .call
  callee : f.message.codeAddress = some manager
  recipient : f.message.context.recipient = manager
  caller : f.message.context.caller = o
  installed : f.checkpoint.world.state.getCode o = ownerCode
  managerOrdinary : ¬ f.message.context.block.rules.isPrecompile manager
  ownerOrdinary : ¬ f.message.context.block.rules.isPrecompile o
  locked : Locked f.checkpoint.world
  direct : getDelegatedCodeAddress ownerCode = none
  warm : o ∈ f.checkpoint.accessedAddresses
  managerWarm : manager ∈ f.checkpoint.accessedAddresses
  room : f.message.context.depthLeft ≠ 0
  gas : 58730 ≤ f.message.gas
  width : f.message.gas < 2 ^ 256
  level : f.message.context.depthLeft = ctx.depthLeft - 1
  block : f.message.context.block = ctx.block
  world : Lp.unlockedWorld f.checkpoint.world = Lp.callbackWorld W ctx.caller o
  floor : except64th (G - 4258) ≤ f.message.gas
  upper : f.message.gas ≤ G

/-- The outer request reached this specific manager call. -/
def Lp.ReachedUnlock (start : Frame.Running) (f : Frame) : Prop :=
  ∃ atCall p pc, Nonempty (Frame.Run.Prefix start atCall) ∧
    step atCall = .ok (.spawn f p pc) ∧ Lp.Ours f.message.context

/-- Composing the two actual spawns identifies the callback inside the request. -/
theorem Lp.ReachedUnlock.actual {start : Frame.Running} {f child : Frame} {s : Frame.State}
    (reached : Lp.ReachedUnlock start f) (entry : Lp.OwnerEntry f child s) :
    Lp.ActualCallback start child s := by
  obtain ⟨atCall, p, pc, before, spawn, ours⟩ := reached
  obtain ⟨entered, site, q, qc, beginRun, path, call, enterChild⟩ := entry
  exact ⟨atCall, f, p, pc, entered, site, q, qc, before, spawn, ours, beginRun, path, call, enterChild⟩

/-- Run the manager's side of the request with a continuation at actual entry. -/
theorem Lp.OwnerUnlock.finish {f : Frame} {ctx : CallContext} {G : Nat} {W : World}
    {o : Address} {ownerCode : ByteArray} {t : U256} {x min0 min1 : Nat}
    {c0 c1 r : Address} {Qc : World → List CallView.Item → Prop}
    (h : Lp.OwnerUnlock f ctx G W o ownerCode t x min0 min1 c0 c1 r)
    (executeCallback : ∀ (child : Frame) (state : Frame.State),
      child.message.context.recipient = o →
      child.message.context.code = ownerCode →
      child.message.context.caller = manager →
      child.message.context.value = 0 →
      child.message.context.isStatic = false →
      child.message.context.depthLeft = ctx.depthLeft - 2 →
      child.message.context.block = ctx.block →
      child.message.context.calldata =
        Lp.callbackCalldataWith t x min0 min1 c0 c1 r →
      child.checkpoint.world = Lp.callbackWorld W ctx.caller o →
      except64th (except64th (G - 4258) - 1190) ≤ child.message.gas →
      child.message.gas ≤ G →
      child.message.gas < 2 ^ 256 →
      Sh (Lp.callbackWorld W ctx.caller o) state [] Memory.empty child.message.gas 0 →
      manager ∈ state.accessedAddresses →
      Lp.OwnerEntry f child state →
      ∃ out, RunKeeps ⟨0, child.message.context, state⟩
        (.ok (.finished PositionManager.GasCallback.modifyLiquiditiesUnlockReply out)) (Qc out.world) ∧
        (out.world.transientStorage.getD manager .empty).get PoolManager.countSlotU256 = 0) :
    ∃ running out, enter f = .run running ∧
      RunKeeps running (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
        (Lp.OwnerCallbackKept Qc out.world) ∧ Locked out.world := by
  refine Lp.manager_unlock_for_owner (Qc := Qc) h.request h.packet h.kind h.callee h.recipient
    h.caller h.installed h.managerOrdinary h.ownerOrdinary h.locked h.direct h.warm h.managerWarm
    h.room h.gas h.width ?_
  intro callback state recipient code caller value isStatic remaining block data world
    lower upper cbWidth initial warm reached
  have level : callback.message.context.depthLeft = ctx.depthLeft - 2 := by
    rw [remaining, h.level]
    omega
  rw [h.world] at initial world
  exact executeCallback callback state recipient code caller value isStatic level (block.trans h.block)
    data world ((except64th_mono (Nat.sub_le_sub_right h.floor 1190)).trans lower)
    (upper.trans h.upper) cbWidth initial warm reached

/-- The position manager reaches a locked manager call with this request, then
clears its own lock once the manager has returned a valid response. -/
theorem Lp.withdrawalUntil_finishesWithUnlock {ctx : CallContext}
    {s : Frame.State}
    {G : Nat} {W : World} {Qc : World → List CallView.Item → Prop}
    (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 2 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hg : 64000 ≤ G) (hG : G < 2 ^ 256)
    (executeUnlock : ∀ f, Lp.OwnerUnlock f ctx G W Posm.addr Posm.code t x min0 min1
      (Lp.currency w t 0) (Lp.currency w t 1) r → Lp.ReachedUnlock ⟨0, ctx, s⟩ f →
      ∃ running out, enter f = .run running ∧
        RunKeeps running (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
          (Lp.OwnerCallbackKept Qc out.world) ∧ Locked out.world) :
    ∃ out, RunKeeps ⟨0, ctx, s⟩ (.ok (.finished [] out))
      (Lp.WithdrawalEnvelopeCalls ctx fun items => ∃ wc, out.world.state = wc.state ∧ Qc wc items) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧ Locked out.world := by
  let c0 := Lp.currency w t 0
  let c1 := Lp.currency w t 1
  have request : PositionManager.GasToCall.Req ctx (Nat.toU256 deadline) :=
    Lp.withdrawalUntil_req w t x r deadline hcode hfork hcd hlive hdl hstatic
  have managerOrdinary : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none := by
    rw [managerWord_toAddress, show (W.state.get manager).code = managerCode from hmgr]
    exact managerCode_not_designator
  obtain ⟨acc, unlockOut, out, _, run, lockedOut, ready, paid, cleared⟩ :=
    PositionManager.GasCallback.modifyLiquidities_successfulRunKeepsAt (unlockPost := fun out => Locked out.world)
      (Qu := fun wu L => CallView.CallsAre L [fun callback inside =>
        callback.ranCode = true ∧ CallView.succeeded callback.result = true ∧
        (∃ cr raw, ∃ run : Frame.Run cr (.exit raw),
          cr.context = callback.message.context ∧ inside = CallView.tried run) ∧
        ∃ wc, wu.state = wc.state ∧ Qc wc (CallView.calls inside)])
      request (Lp.lockClear_of_noRequest hrec hlock) managerOrdinary (by omega) hfresh (by omega) hG
      (by
        intro atCall access preCall child spawn saved floor width
        have managerRecipient : child.message.context.recipient = manager := managerWord_toAddress
        have mgrCode : child.message.context.code = managerCode := by
          change (W.state.get managerWord.toAddress).code = managerCode
          rw [managerWord_toAddress]
          exact hmgr
        have packet : child.message.context.calldata = Lp.unlockCalldata t x min0 min1 c0 c1 r := by
          dsimp only [child, PositionManager.GasToCall.unlockChild, callMessage]
          rw [hcd]
          exact Lp.unlock_calldata_until w t x r deadline
        have static : child.message.context.isStatic = false := by
          change (false || ctx.isStatic) = false
          simp only [Bool.false_or, hstatic]
        have managerReq := Lp.unlock_req t x min0 min1 c0 c1 r mgrCode hfork packet rfl static
        have lockedEntry : Locked child.checkpoint.world := by
          rw [saved]
          exact Lp.locked_lockedWorld hrec hlocked
        have installed : child.checkpoint.world.state.getCode Posm.addr = Posm.code := by
          rw [saved]
          exact hposm
        have managerWarm : manager ∈ child.checkpoint.accessedAddresses := by
          rw [← managerWord_toAddress]
          exact callCheckpoint_callee_warm
        have room : child.message.context.depthLeft ≠ 0 := by
          change ctx.depthLeft - 1 ≠ 0
          omega
        have managerGas : 58730 ≤ child.message.gas := by
          apply Nat.le_trans _ floor
          have lower : 59742 ≤ G - 4258 := by omega
          exact Nat.le_trans (by decide : 58730 ≤ except64th 59742) (except64th_mono lower)
        have unlockLe : child.message.gas ≤ G :=
          (except64th_le _).trans (by omega)
        have managerPrecompile : ¬ child.message.context.block.rules.isPrecompile manager :=
          (forks_notPrecompile _ hfork).1
        -- The position manager, warm where the request starts, is warm in the `unlock` call's
        -- checkpoint, so the callback's `CALL` prices it warm.
        have ownerWarm : Posm.addr ∈ child.checkpoint.accessedAddresses :=
          preCall.elim fun path => step_spawn_accessedAddresses spawn (path.warm hwarm)
        have ownerPrecompile : ¬ child.message.context.block.rules.isPrecompile Posm.addr :=
          (forks_notPrecompile _ hfork).2
        have unlocked : Lp.unlockedWorld child.checkpoint.world = Lp.callbackWorld W ctx.caller := by
          rw [saved]
          unfold Lp.unlockedWorld Lp.callbackWorld PositionManager.GasToCall.lockedWorld
          rw [hrec]
          rfl
        exact executeUnlock child
          ⟨managerReq, packet, rfl, congrArg some managerWord_toAddress, managerRecipient, hrec,
            installed, managerPrecompile, ownerPrecompile, lockedEntry, Posm.code_not_designator,
            ownerWarm, managerWarm, room, managerGas, width, rfl, rfl, unlocked, floor, unlockLe⟩
          ⟨atCall, _, _, preCall, spawn, .inl ⟨managerRecipient, mgrCode⟩⟩)
  have outState : out.world.state = unlockOut.world.state := by rw [ready.world]; rfl
  refine ⟨out, run.mono fun L hL => CallView.CallsAre.mono (.cons (fun _ _ ⟨a1, a2, a3, inner⟩ =>
      ⟨a1, a2, a3, CallView.CallsAre.mono (.cons (fun _ _ ⟨b1, b2, b3, wc, same, q⟩ =>
        ⟨b1, b2, b3, wc, outState.trans same, q⟩) .nil) inner⟩) .nil) hL,
    paid, cleared, (PoolManager.v4_locked_iff_flag out.world).2 ?_⟩
  rw [ready.world, hrec]
  change ((unlockOut.world.transientStorage.setStorageValue Posm.addr PositionManager.GasToCall.lockKey 0).getD
    manager .empty).get PoolManager.unlockedSlotU256 = 0
  rw [TransientStorage.getD_setStorageValue_ne _ (by decide +kernel : Posm.addr ≠ manager)]
  exact (PoolManager.v4_locked_iff_flag unlockOut.world).1 lockedOut

/-- **The withdrawal frame's calls, exactly**: `Lp.withdrawalUntil_finishesWithCallbackBounded`
keeping the calls. The frame makes one call, the `unlock`, made in its context with code that ran;
that call makes one call, the `unlockCallback`, with code that ran, whose run keeps `Qc wc` for a
world `wc` with the state the frame finishes in (the callback's, `unlock`'s and the frame's exits
write only transient words). -/
theorem Lp.withdrawalUntil_finishesWithCallbackKeepsTo {ctx : CallContext}
    {s : Frame.State}
    {G : Nat} {W : World} {Qc : World → List CallView.Item → Prop}
    (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 2 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hg : 64000 ≤ G) (hG : G < 2 ^ 256)
    (executeCallback : ∀ (child : Frame) (state : Frame.State),
      child.message.context.recipient = Posm.addr →
      child.message.context.code = Posm.code →
      child.message.context.caller = manager →
      child.message.context.value = 0 →
      child.message.context.isStatic = false →
      child.message.context.depthLeft = ctx.depthLeft - 2 →
      child.message.context.block = ctx.block →
      child.message.context.calldata =
        Lp.callbackCalldataWith t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r →
      child.checkpoint.world = Lp.callbackWorld W ctx.caller →
      except64th (except64th (G - 4258) - 1190) ≤ child.message.gas →
      child.message.gas ≤ G →
      child.message.gas < 2 ^ 256 →
      Sh (Lp.callbackWorld W ctx.caller) state [] Memory.empty child.message.gas 0 →
      manager ∈ state.accessedAddresses →
      Lp.ActualCallback ⟨0, ctx, s⟩ child state →
      ∃ out, RunKeeps ⟨0, child.message.context, state⟩
        (.ok (.finished PositionManager.GasCallback.modifyLiquiditiesUnlockReply out)) (Qc out.world) ∧
        (out.world.transientStorage.getD manager .empty).get PoolManager.countSlotU256 = 0) :
    ∃ out, RunKeeps ⟨0, ctx, s⟩ (.ok (.finished [] out))
      (Lp.WithdrawalEnvelopeCalls ctx fun items => ∃ wc, out.world.state = wc.state ∧ Qc wc items) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧ Locked out.world := by
  refine Lp.withdrawalUntil_finishesWithUnlock (Qc := Qc) w t x r deadline hcode hfork hcd hlive
    hdl hstatic hdepth hrec hlock hlocked hmgr hposm hfresh hwarm hg hG ?_
  intro f unlock reached
  refine unlock.finish ?_
  intro child state rec code caller value static depth block packet saved lower upper width fresh warm entry
  exact executeCallback child state rec code caller value static depth block packet saved lower upper
    width fresh warm (reached.actual entry)

/-- `Lp.withdrawalUntil_finishesWithCallbackKeepsTo` with a callback record blind to its world. -/
theorem Lp.withdrawalUntil_finishesWithCallbackKeeps {ctx : CallContext}
    {s : Frame.State}
    {G : Nat} {W : World} {Qc : List CallView.Item → Prop}
    (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 2 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hg : 64000 ≤ G) (hG : G < 2 ^ 256)
    (executeCallback : ∀ (child : Frame) (state : Frame.State),
      child.message.context.recipient = Posm.addr →
      child.message.context.code = Posm.code →
      child.message.context.caller = manager →
      child.message.context.value = 0 →
      child.message.context.isStatic = false →
      child.message.context.depthLeft = ctx.depthLeft - 2 →
      child.message.context.block = ctx.block →
      child.message.context.calldata =
        Lp.callbackCalldataWith t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r →
      child.checkpoint.world = Lp.callbackWorld W ctx.caller →
      except64th (except64th (G - 4258) - 1190) ≤ child.message.gas →
      child.message.gas ≤ G →
      child.message.gas < 2 ^ 256 →
      Sh (Lp.callbackWorld W ctx.caller) state [] Memory.empty child.message.gas 0 →
      manager ∈ state.accessedAddresses →
      ∃ out, RunKeeps ⟨0, child.message.context, state⟩
        (.ok (.finished PositionManager.GasCallback.modifyLiquiditiesUnlockReply out)) Qc ∧
        (out.world.transientStorage.getD manager .empty).get PoolManager.countSlotU256 = 0) :
    ∃ out, RunKeeps ⟨0, ctx, s⟩ (.ok (.finished [] out)) (Lp.WithdrawalEnvelopeCalls ctx Qc) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧ Locked out.world := by
  obtain ⟨out, run, rest⟩ := Lp.withdrawalUntil_finishesWithCallbackKeepsTo (Qc := fun _ => Qc)
    w t x r deadline hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hfresh hwarm hg hG
    fun child state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 _ =>
      executeCallback child state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
  exact ⟨out, run.mono fun L hL => CallView.CallsAre.mono (.cons (fun _ _ ⟨a1, a2, a3, inner⟩ =>
      ⟨a1, a2, a3, CallView.CallsAre.mono (.cons (fun _ _ ⟨b1, b2, b3, _, _, q⟩ =>
        ⟨b1, b2, b3, q⟩) .nil) inner⟩) .nil) hL, rest⟩

private theorem Lp.withdrawalUntil_finishesWithCallbackBounded {ctx : CallContext}
    {s : Frame.State}
    {G : Nat} {W : World}
    (w : World) (t : U256) (x : Nat) (r : Address) (deadline : Nat) {min0 min1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith w t x deadline min0 min1 r)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 2 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hg : 64000 ≤ G) (hG : G < 2 ^ 256)
    (executeCallback : ∀ (child : Frame) (state : Frame.State),
      child.message.context.recipient = Posm.addr →
      child.message.context.code = Posm.code →
      child.message.context.caller = manager →
      child.message.context.value = 0 →
      child.message.context.isStatic = false →
      child.message.context.depthLeft = ctx.depthLeft - 2 →
      child.message.context.block = ctx.block →
      child.message.context.calldata =
        Lp.callbackCalldataWith t x min0 min1 (Lp.currency w t 0) (Lp.currency w t 1) r →
      child.checkpoint.world = Lp.callbackWorld W ctx.caller →
      except64th (except64th (G - 4258) - 1190) ≤ child.message.gas →
      child.message.gas ≤ G →
      child.message.gas < 2 ^ 256 →
      Sh (Lp.callbackWorld W ctx.caller) state [] Memory.empty child.message.gas 0 →
      manager ∈ state.accessedAddresses →
      ∃ out, Nonempty (Frame.Run ⟨0, child.message.context, state⟩
        (.exit (.ok (.finished PositionManager.GasCallback.modifyLiquiditiesUnlockReply out)))) ∧
        (out.world.transientStorage.getD manager .empty).get PoolManager.countSlotU256 = 0) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧ Locked out.world := by
  obtain ⟨out, keeps, rest⟩ := Lp.withdrawalUntil_finishesWithCallbackKeeps (Qc := fun _ => True)
    w t x r deadline hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hfresh hwarm
    hg hG (fun child state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
      obtain ⟨out, ⟨run⟩, zero⟩ :=
        executeCallback child state a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
      exact ⟨out, ⟨run, trivial⟩, zero⟩)
  exact ⟨out, keeps.nonempty, rest⟩

/-- `Lp.withdrawalUntil_finishesWithCallbackBounded` at the largest deadline, `2^256 − 1`. -/
private theorem Lp.withdrawal_finishesWithCallbackBounded {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World}
    (w : World) (t : U256) (x : Nat) (r : Address)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawal w t x r) (hstatic : ctx.isStatic = false)
    (hdepth : 2 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode)
    (hposm : W.state.getCode Posm.addr = Posm.code)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hg : 64000 ≤ G) (hG : G < 2 ^ 256)
    (executeCallback : ∀ (child : Frame) (state : Frame.State),
      child.message.context.recipient = Posm.addr →
      child.message.context.code = Posm.code →
      child.message.context.caller = manager →
      child.message.context.value = 0 →
      child.message.context.isStatic = false →
      child.message.context.depthLeft = ctx.depthLeft - 2 →
      child.message.context.block = ctx.block →
      child.message.context.calldata =
        Lp.callbackCalldata t x (Lp.currency w t 0) (Lp.currency w t 1) r →
      child.checkpoint.world = Lp.callbackWorld W ctx.caller →
      except64th (except64th (G - 4258) - 1190) ≤ child.message.gas →
      child.message.gas ≤ G →
      child.message.gas < 2 ^ 256 →
      Sh (Lp.callbackWorld W ctx.caller) state [] Memory.empty child.message.gas 0 →
      manager ∈ state.accessedAddresses →
      ∃ out, Nonempty (Frame.Run ⟨0, child.message.context, state⟩
        (.exit (.ok (.finished PositionManager.GasCallback.modifyLiquiditiesUnlockReply out)))) ∧
        (out.world.transientStorage.getD manager .empty).get PoolManager.countSlotU256 = 0) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧ Locked out.world :=
  Lp.withdrawalUntil_finishesWithCallbackBounded w t x r (2 ^ 256 - 1) hcode hfork
    (hcd.trans (Lp.withdrawal_eq_until _ _ _ _)) (Lp.live_maxDeadline ctx) (by decide) hstatic
    hdepth hrec hlock hlocked hmgr hposm hfresh hwarm hg hG executeCallback

/-- Accounting and transfer conditions for the actual zero-modification CALL.
The two credit keys are those read by the deployed TAKE_PAIR decoder. -/
def Lp.ZeroModifyContinuation (W : World) (a : Address) (t : U256)
    (site : Frame.Running) (access g0 g1 d0 d1 : Nat) : Prop :=
  let child := modifyChild site.context (Lp.callbackWorld W a) site.state
    (Lp.vals W a t 0) site.state.machine.gasLeft access
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let hi := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo hi (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo hi 1
  let growth1 := PoolManager.insideWord V C.recipient base lo hi 2
  let fees := PoolManager.feesDeltaWord
    (feeMulDivWord (growth0 - sget V C (slot + 1)) liq)
    (feeMulDivWord (growth1 - sget V C (slot + 2)) liq)
  let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let events := modifyEventMemory (freshZeroPositionMemory C)
  let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let checkpoints := positionCheckpointWorld V C.recipient slot growth0 growth1
  let first := accountDeltaWorld checkpoints C postKey0 high
  let final := accountDeltaWorld first C postKey1 low
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  let key0 := currencyDeltaKey site.context currency0
  let key1 := currencyDeltaKey site.context currency1
  let selected := takePairRecipient site.context final (cw site.context 0x264)
  let count := fun world => tget world C PoolManager.countSlotU256
  let lowCredit := fun world => tget world C key1
  let posted0 := PoolManager.GasUnlock.takePostedWorld final managerWord.toAddress key0
  let posted1 := fun world => PoolManager.GasUnlock.takePostedWorld world managerWord.toAddress key1
  Lp.ModifyOwed W a t 0 C ∧ liq ≠ 0 ∧
  (growth0 - sget V C (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
  (growth1 - sget V C (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
  key0 ≠ key1 ∧ key0 ≠ PoolManager.countSlotU256 ∧ key1 ≠ PoolManager.countSlotU256 ∧
  tget V C key0 = 0 ∧ tget V C key1 = 0 ∧ count V = 0 ∧
  TakePairStage site.context final currency0 selected ∧
  (takePairCredit site.context final currency0 = 0 →
    TakePairStage site.context final currency1 selected) ∧
  (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call 0x2a0 0, false⟩ 0x3f52) →
    take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = final →
    takePairCredit site.context final currency0 ≠ 0 →
    TakePairTransferWithPostedWorld take (currency0.and addrMask) posted0 g0 d0
      (fun world => TakePairStage site.context world currency1 selected ∧
        count world = count posted0 ∧ lowCredit world = lowCredit posted0)) ∧
  (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call 0x2c0 0, false⟩ 0x3f52) →
    take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = low →
    count take.checkpoint.world = (if low = 0 then 0 else 1) →
    takePairCredit site.context take.checkpoint.world currency1 ≠ 0 →
    TakePairTransferWithPostedWorld take (currency1.and addrMask) (posted1 take.checkpoint.world)
      g1 d1 (fun world => count world = count (posted1 take.checkpoint.world)))

/-- **What the walk of a zero-amount removal takes of the manager's books**: the ten conditions of
`Lp.ZeroModifyContinuation` that precede the two takes' transfers, over the same words. -/
def Lp.ZeroModifyBooks (W : World) (a : Address) (t : U256) (site : Frame.Running)
    (access : Nat) (o : Address := Posm.addr) : Prop :=
  let child := modifyChild site.context (Lp.callbackWorld W a o) site.state
    (Lp.vals W a t 0) site.state.machine.gasLeft access
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let hi := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo hi (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo hi 1
  let growth1 := PoolManager.insideWord V C.recipient base lo hi 2
  let key0 := currencyDeltaKey site.context (cw site.context 0x224)
  let key1 := currencyDeltaKey site.context (cw site.context 0x244)
  Lp.ModifyOwed W a t 0 C o ∧ liq ≠ 0 ∧
  (growth0 - sget V C (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
  (growth1 - sget V C (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
  key0 ≠ key1 ∧ key0 ≠ PoolManager.countSlotU256 ∧ key1 ≠ PoolManager.countSlotU256 ∧
  tget V C key0 = 0 ∧ tget V C key1 = 0 ∧ tget V C PoolManager.countSlotU256 = 0

/-- The book conditions are the walk's own: its first ten. -/
theorem Lp.ZeroModifyContinuation.books {W : World} {a : Address} {t : U256}
    {site : Frame.Running} {access g0 g1 d0 d1 : Nat}
    (inputs : Lp.ZeroModifyContinuation W a t site access g0 g1 d0 d1) :
    Lp.ZeroModifyBooks W a t site access := by
  unfold Lp.ZeroModifyContinuation at inputs
  obtain ⟨owed, held, fits0, fits1, keys, keyCount0, keyCount1, empty0, empty1, countEmpty, _⟩ :=
    inputs
  exact ⟨owed, held, fits0, fits1, keys, keyCount0, keyCount1, empty0, empty1, countEmpty⟩

private theorem zeroCallback_afterHookDisabled (h : Address) (off : hookHas h 8 = false) :
    h.toU256.and 0x100 = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_and, show (0x100 : U256).toNat = 2 ^ 8 from rfl,
    show (0 : U256).toNat = 0 from rfl]
  have bitOff : h.toU256.toNat.testBit 8 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    unfold hookHas bits at off
    rw [addressWord_toNat]
    exact off
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases same : 8 = i
  · subst i
    rw [bitOff, Bool.false_and]
  · rw [decide_eq_false same, Bool.and_false]

private theorem zeroCallback_signedGuard {old : U256} (empty : old = 0) (lane : U256) :
    old.sltCheck 0 = (old + lane).sltCheck lane := by
  have zeroAdd : (0 : U256) + lane = lane :=
    (U256.add_comm (xs := 0) (ys := lane)).trans (U256.add_zero lane)
  simp only [empty, zeroAdd, WordBits.sltCheck_eq, lt_irrefl, ite_false]

/-- Finish an actual unnotified zero-amount request and relock both frames.
The scoped continuation supplies the accounting and transfer conditions
at the modification CALL selected by the execution prefix. -/
theorem Lp.withdrawalUntil_zero_finishesCountedKeeps {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (recipient : Address)
    (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t 0 recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t 0).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.ZeroModifyContinuation W ctx.caller t site access g0 g1 d0 d1) :
    ∃ out, RunKeeps ⟨0, ctx, s⟩ (.ok (.finished [] out))
      (Lp.WithdrawalCalls W ctx t 0 0 0 recipient) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world := by
  obtain ⟨outerMinimum, floorBound, modGrant⟩ := within.floor_bounds hgas
  have prefixM := within.1
  have floorBound' :
      21471 + M + (841 + (650 + PositionManager.GasCallback.takePairBodyGas g0 g1)) ≤
        except64th (except64th (G - 4258) - 1190) := by
    exact floorBound
  have callbackMinimum : 21471 ≤ except64th (except64th (G - 4258) - 1190) := by omega
  refine Lp.withdrawalUntil_finishesWithCallbackKeeps
    (Qc := Lp.WithdrawalCallbackCalls W ctx.caller t 0 0 0 recipient) W t 0 recipient deadline hcode hfork hcd
    hlive hdl hstatic
    (by omega) hrec hlock hlocked hmgr hposm hfresh hwarm outerMinimum (by omega) ?_
  intro callback state rec code caller value static depth block packet saved callbackFloor
    callbackLe width fresh mgrWarm
  have cbFork : callback.message.context.block.fork ∈ managerForks := by rwa [block]
  have cbDepth : 2 + max d0 d1 ≤ callback.message.context.depthLeft := by omega
  have cbMin : 21471 ≤ callback.message.gas := callbackMinimum.trans callbackFloor
  obtain ⟨site, callbackWalk, atCall, context, siteLo, siteHi, child, pending, _, spawned,
      childFloor, _, _, childCaller, childRec, _, _, _, _, _, childPacket, childWorld, _, _, _, _,
      paid, access, accessBound, modeled, pendingEq⟩ :=
    Lp.callback_opens_modify (W := W) ctx.caller t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient
      code cbFork packet value (by omega) rec caller hside (Nat.zero_le _) hmgr fresh mgrWarm cbMin width
  have model : child = modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
      (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access := by
    simpa only [context] using modeled
  rw [model, pendingEq] at spawned
  rw [model] at childFloor childCaller childRec childPacket childWorld
  have enough : 76414 ≤
      (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
        (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access).message.gas := by
    have hmod := (modGrant.trans (except64th_mono (Nat.sub_le_sub_right callbackFloor 21471))).trans childFloor
    omega
  have siteLo' : callback.message.gas - 21371 ≤ site.state.machine.gasLeft := siteLo
  have siteHi' : site.state.machine.gasLeft ≤ callback.message.gas := siteHi
  have siteHiG : site.state.machine.gasLeft ≤ G := siteHi'.trans callbackLe
  have request : PositionManager.GasCallback.Req site.context (Lp.vals W ctx.caller t 0) := by
    rw [context]
    exact Lp.callback_req W ctx.caller t 0 _ _ recipient code cbFork packet value caller
  have siteDepth : 2 + max d0 d1 ≤ site.context.depthLeft :=
    Eq.mpr (congrArg (fun c : CallContext => 2 + max d0 d1 ≤ c.depthLeft) context) cbDepth
  have siteStatic : site.context.isStatic = false := by rwa [context]
  have sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient := by
    rwa [context]
  have installed : ((Lp.callbackWorld W ctx.caller).state.get managerWord.toAddress).code =
      PoolManager.code := by
    rw [Lp.callbackWorld_state, managerWord_toAddress, PoolManager.code_eq_managerCode]
    exact hmgr
  have inputs := accounting callback state site access rec code caller value static depth block packet
    saved callbackFloor callbackLe fresh (callbackWalk.map Subtype.val) atCall context siteLo' siteHiG accessBound spawned
  unfold Lp.ZeroModifyContinuation at inputs
  -- Name exactly the terms in the checked callback's antecedents.
  let child := modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
    (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let hi := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo hi (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo hi 1
  let growth1 := PoolManager.insideWord V C.recipient base lo hi 2
  let fees := PoolManager.feesDeltaWord
    (feeMulDivWord (growth0 - sget V C (slot + 1)) liq)
    (feeMulDivWord (growth1 - sget V C (slot + 2)) liq)
  let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let m := freshZeroPositionMemory C
  let events := modifyEventMemory m
  let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let checkpoints := positionCheckpointWorld V C.recipient slot growth0 growth1
  let first := accountDeltaWorld checkpoints C postKey0 high
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  let key0 := currencyDeltaKey site.context currency0
  let key1 := currencyDeltaKey site.context currency1
  obtain ⟨owed, live, fits0, fits1, keys, keyCount0, keyCount1, empty0, empty1, countEmpty,
      stage0, skip0, transfer0, transfer1⟩ := inputs
  obtain ⟨childSumLo, childSumHi⟩ :=
    Lp.modifyChild_gasBounds (ctx := site.context) (before := Lp.callbackWorld W ctx.caller)
      (s := site.state) (v := Lp.vals W ctx.caller t 0)
      accessBound siteLo' siteHi' callbackLe cbMin
  have reserve : 75573 + 841 + 650 + PositionManager.GasCallback.takePairBodyGas g0 g1 ≤
      child.checkpoint.gasLeft + child.message.gas := by
    dsimp only [child]
    omega
  have resumeWidth : child.checkpoint.gasLeft + child.message.gas + 66200 < 2 ^ 256 := by
    dsimp only [child]
    omega
  have facts : PoolManager.GasModify.Facts V C := by
    change V = Lp.callbackWorld W ctx.caller at childWorld
    rw [childWorld]
    exact Lp.modify_facts W ctx.caller t 0 childPacket (quiet.caller_ne childCaller) childRec quiet owed
  have hookWord : cw C 0x84 = (Lp.poolKey W t).hooks.toU256 :=
    Lp.modify_cw W t 0 childPacket 0x84 4 _ (by decide +kernel) rfl
  have disabled : ((cw C 0x84).and PoolManager.mask160W).and 0x100 = 0 := by
    rw [hookWord, show PoolManager.mask160W = addrMask by decide +kernel, and_mask160_addr]
    exact zeroCallback_afterHookDisabled _ quiet.2
  have callbackWord0 : currency0 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x224 17 _ (by decide +kernel) rfl
  have callbackWord1 : currency1 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x244 18 _ (by decide +kernel) rfl
  have modWord0 : cw C 0x4 = currency0.and addrMask := by
    rw [callbackWord0, and_mask160_addr]
    exact Lp.modify_cw W t 0 childPacket 0x4 0 _ (by decide +kernel) rfl
  have modWord1 : cw C 0x24 = currency1.and addrMask := by
    rw [callbackWord1, and_mask160_addr]
    exact Lp.modify_cw W t 0 childPacket 0x24 1 _ (by decide +kernel) rfl
  have payer : C.caller = site.context.recipient := rfl
  obtain ⟨_, _, _, _, _, currencyMem0, currencyMem1⟩ := positionFeeMemory_facts V C false
  have event0 : events.wordAt 0xa0 = currency0.and addrMask :=
    (modifyEventMemory_wordAt m 0xa0 (by decide)).trans (currencyMem0.trans modWord0)
  have event1 : events.wordAt 0xc0 = currency1.and addrMask :=
    (modifyEventMemory_wordAt m 0xc0 (by decide)).trans (currencyMem1.trans modWord1)
  have mapped0 : postKey0 = key0 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0) = _
    rw [payer, event0]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency0
  have mapped1 : postKey1 = key1 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0) = _
    rw [payer, event1]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency1
  have old0 : tget checkpoints C postKey0 = 0 := by
    rw [mapped0]
    exact empty0
  have checkpoint1 : tget checkpoints C postKey1 = 0 := by
    rw [mapped1]
    exact empty1
  have old1 : tget first C postKey1 = 0 := by
    have unchanged := (equalFees_postedWords (key0 := postKey0) (key1 := postKey1)
      (high := high) (low := 0) checkpoints C
      (fun eq => keys (mapped0.symm.trans (eq.trans mapped1)))
      (fun eq => keyCount0 (mapped0.symm.trans eq)) (fun eq => keyCount1 (mapped1.symm.trans eq))
      old0 checkpoint1 countEmpty).2.1
    change tget (accountDeltaWorld first C postKey1 0) C postKey1 = 0 at unchanged
    have zeroPosting : accountDeltaWorld first C postKey1 0 = first := by
      unfold accountDeltaWorld
      exact ite_eq_left (show (0 : U256) = 0 from rfl)
    exact Eq.mp (congrArg (fun w : World => tget w C postKey1 = 0) zeroPosting) unchanged
  obtain ⟨out, middle, tail, countZero⟩ :=
    PositionManager.GasCallback.callback_zeroModify_finishCountZeroWithQueries .leaf (r := site)
      (v := Lp.vals W ctx.caller t 0) (before := Lp.callbackWorld W ctx.caller)
      (L := site.state.machine.gasLeft) (acc := access)
      (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1) request (PositionManager.GasCallback.lanesMeet_zero _) paid siteStatic siteDepth
      installed (by rfl) flag spawned facts disabled enough live fits0 fits1
      (fun _ => zeroCallback_signedGuard old0 high) (fun _ => zeroCallback_signedGuard old1 low)
      modWord0 modWord1 keys keyCount0 keyCount1 empty0 empty1 countEmpty
      reserve resumeWidth stage0 skip0 transfer0 transfer1
  have childReq : PoolManager.GasModify.Req C :=
    PositionManager.GasCallback.modifyChild_req (ctx := site.context) (W := Lp.callbackWorld W ctx.caller)
      (s := site.state) (v := Lp.vals W ctx.caller t 0) (L := site.state.machine.gasLeft) (acc := access)
      request.fork installed siteStatic
  have zeroDelta : U256.signextend 0xf (cw C 0xe4) = 0 := by
    have arg : cw C 0xe4 = 0 - (Lp.vals W ctx.caller t 0).x :=
      PositionManager.GasCallback.modifyChild_deltaWord (ctx := site.context)
        (W := Lp.callbackWorld W ctx.caller) (s := site.state) (v := Lp.vals W ctx.caller t 0)
        (L := site.state.machine.gasLeft) (acc := access)
    rw [arg, show (Lp.vals W ctx.caller t 0).x = 0 from rfl, U256.sub_self]
    decide
  have notPrecompile : ¬ C.block.rules.isPrecompile managerWord.toAddress :=
    childReq.fork.not_precompile (by decide +kernel)
  obtain ⟨_, running, modOut, _, meter, sub, trail, entered, modRun, _, _, _, _, _, settled⟩ :=
    PoolManager.GasModify.modifyZero_successfulCallKeeps (f := child) (a := managerWord.toAddress)
      rfl rfl notPrecompile childReq facts zeroDelta disabled
      ((show 75573 ≤ 76414 by decide).trans enough) live fits0 fits1
      (fun _ => zeroCallback_signedGuard old0 high) (fun _ => zeroCallback_signedGuard old1 low)
  obtain ⟨walk⟩ := callbackWalk
  refine ⟨out, RunKeeps.prefix walk (tail.mono ?_), by simpa only [managerWord_toAddress] using countZero⟩
  intro items calls
  exact Lp.WithdrawalCallbackCalls.of_settled site access _ middle delta fees sitePacket
    ⟨running, modOut, _, meter, sub, trail, entered, modRun.nonempty, settled⟩
    (modRun.childKeeps entered) calls

/-- The successful request returns with both locks restored. -/
theorem Lp.withdrawalUntil_zero_finishesCounted {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (recipient : Address)
    (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t 0 recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t 0).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.ZeroModifyContinuation W ctx.caller t site access g0 g1 d0 d1) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world := by
  obtain ⟨out, keeps, rest⟩ := Lp.withdrawalUntil_zero_finishesCountedKeeps t recipient deadline
    hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside
    quiet flag hfresh hwarm hG within hgas accounting
  exact ⟨out, keeps.nonempty, rest⟩

/-- `Lp.withdrawalUntil_zero_finishesCounted` at the largest deadline, `2^256 − 1`. -/
theorem Lp.withdrawal_zero_finishesCounted {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (recipient : Address) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawal W t 0 recipient) (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t 0).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.ZeroModifyContinuation W ctx.caller t site access g0 g1 d0 d1) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world :=
  Lp.withdrawalUntil_zero_finishesCounted t recipient (2 ^ 256 - 1) hcode hfork
    (hcd.trans (Lp.withdrawal_eq_until _ _ _ _)) (Lp.live_maxDeadline ctx) (by decide) hstatic
    hdepth hrec hlock hlocked hmgr hposm hside quiet flag hfresh hwarm hG within hgas accounting

/-- **What the zero-amount removal returns** (for the withdrawal run's after-world). The settled
result `result` of the modification child at `site`, for the request of amount `0` by `a`, is a
success whose output is the two words `delta` and `fees` (the fees owed, `delta` their repacking)
and whose world is `final`: the world the callback is entered from with the position's fee
checkpoints moved to the growth inside its range and the two currency deltas posted. The lets are
those of `Lp.ZeroModifyContinuation`. -/
def Lp.ZeroModifyReturns (W : World) (a : Address) (t : U256) (site : Frame.Running)
    (access : Nat) (result : Except Fault Frame.Result) (o : Address := Posm.addr) : Prop :=
  let child := modifyChild site.context (Lp.callbackWorld W a o) site.state
    (Lp.vals W a t 0) site.state.machine.gasLeft access
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let hi := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo hi (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo hi 1
  let growth1 := PoolManager.insideWord V C.recipient base lo hi 2
  let fees := PoolManager.feesDeltaWord
    (feeMulDivWord (growth0 - sget V C (slot + 1)) liq)
    (feeMulDivWord (growth1 - sget V C (slot + 2)) liq)
  let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let events := modifyEventMemory (freshZeroPositionMemory C)
  let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let checkpoints := positionCheckpointWorld V C.recipient slot growth0 growth1
  let first := accountDeltaWorld checkpoints C postKey0 high
  let final := accountDeltaWorld first C postKey1 low
  ∃ gas meter sub trail,
    result = .ok (.success (delta.toBytes ++ fees.toBytes) gas meter final sub trail)

/-- **The zero-amount removal returns in the world its lets compute, from the books.** At the
removal `CALL` of a zero-amount request's callback frame, with the premises
`Lp.withdrawalUntil_zero_finishesCounted` has there and the walk's book conditions
`Lp.ZeroModifyBooks` (the first ten of `Lp.ZeroModifyContinuation`; the takes' transfers are not
needed), any run of the entered modification child ends, once settled, as `Lp.ZeroModifyReturns`
says. -/
theorem Lp.zeroModifyBooks_returns {W : World} {a : Address} {t : U256} {recipient : Address}
    {site : Frame.Running} {access G g g0 g1 : Nat}
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W a t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G)
    (callbackFloor : except64th (except64th (G - 4258) - 1190) ≤ g)
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.vals W a t 0))
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.vals W a t 0) site.state.machine.gasLeft access
    except64th (g - 21471) ≤ child.message.gas →
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t 0 →
    child.checkpoint.world = Lp.callbackWorld W a →
    Lp.ZeroModifyBooks W a t site access →
    enter child = .run cr → Frame.Run cr (.exit raw) →
    Lp.ZeroModifyReturns W a t site access (raw >>= settle child) := by
  intro child childFloor childCaller childRec childPacket childWorld inputs entered run
  obtain ⟨_, _, modGrant⟩ := within.floor_bounds hgas
  have prefixM := within.1
  have enough : 75573 ≤ child.message.gas := by
    have hmod :=
      (modGrant.trans (except64th_mono (Nat.sub_le_sub_right callbackFloor 21471))).trans childFloor
    omega
  unfold Lp.ZeroModifyBooks at inputs
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let hi := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo hi (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo hi 1
  let growth1 := PoolManager.insideWord V C.recipient base lo hi 2
  let fees := PoolManager.feesDeltaWord
    (feeMulDivWord (growth0 - sget V C (slot + 1)) liq)
    (feeMulDivWord (growth1 - sget V C (slot + 2)) liq)
  let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let m := freshZeroPositionMemory C
  let events := modifyEventMemory m
  let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let checkpoints := positionCheckpointWorld V C.recipient slot growth0 growth1
  let first := accountDeltaWorld checkpoints C postKey0 high
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  let key0 := currencyDeltaKey site.context currency0
  let key1 := currencyDeltaKey site.context currency1
  obtain ⟨owed, live, fits0, fits1, keys, keyCount0, keyCount1, empty0, empty1, countEmpty⟩ :=
    inputs
  have installed : ((Lp.callbackWorld W a).state.get managerWord.toAddress).code =
      PoolManager.code := by
    rw [Lp.callbackWorld_state, managerWord_toAddress, PoolManager.code_eq_managerCode]
    exact hmgr
  have childReq : PoolManager.GasModify.Req C :=
    PositionManager.GasCallback.modifyChild_req (ctx := site.context) (W := Lp.callbackWorld W a)
      (s := site.state) (v := Lp.vals W a t 0) (L := site.state.machine.gasLeft) (acc := access)
      request.fork installed siteStatic
  have zeroDelta : U256.signextend 0xf (cw C 0xe4) = 0 := by
    have arg : cw C 0xe4 = 0 - (Lp.vals W a t 0).x :=
      PositionManager.GasCallback.modifyChild_deltaWord (ctx := site.context)
        (W := Lp.callbackWorld W a) (s := site.state) (v := Lp.vals W a t 0)
        (L := site.state.machine.gasLeft) (acc := access)
    rw [arg, show (Lp.vals W a t 0).x = 0 from rfl, U256.sub_self]
    decide
  have notPrecompile : ¬ C.block.rules.isPrecompile managerWord.toAddress :=
    childReq.fork.not_precompile (by decide +kernel)
  have facts : PoolManager.GasModify.Facts V C := by
    change V = Lp.callbackWorld W a at childWorld
    rw [childWorld]
    exact Lp.modify_facts W a t 0 childPacket (quiet.caller_ne childCaller) childRec quiet owed
  have hookWord : cw C 0x84 = (Lp.poolKey W t).hooks.toU256 :=
    Lp.modify_cw W t 0 childPacket 0x84 4 _ (by decide +kernel) rfl
  have disabled : ((cw C 0x84).and PoolManager.mask160W).and 0x100 = 0 := by
    rw [hookWord, show PoolManager.mask160W = addrMask by decide +kernel, and_mask160_addr]
    exact zeroCallback_afterHookDisabled _ quiet.2
  have callbackWord0 : currency0 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x224 17 _ (by decide +kernel) rfl
  have callbackWord1 : currency1 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x244 18 _ (by decide +kernel) rfl
  have modWord0 : cw C 0x4 = currency0.and addrMask := by
    rw [callbackWord0, and_mask160_addr]
    exact Lp.modify_cw W t 0 childPacket 0x4 0 _ (by decide +kernel) rfl
  have modWord1 : cw C 0x24 = currency1.and addrMask := by
    rw [callbackWord1, and_mask160_addr]
    exact Lp.modify_cw W t 0 childPacket 0x24 1 _ (by decide +kernel) rfl
  have payer : C.caller = site.context.recipient := rfl
  obtain ⟨_, _, _, _, _, currencyMem0, currencyMem1⟩ := positionFeeMemory_facts V C false
  have event0 : events.wordAt 0xa0 = currency0.and addrMask :=
    (modifyEventMemory_wordAt m 0xa0 (by decide)).trans (currencyMem0.trans modWord0)
  have event1 : events.wordAt 0xc0 = currency1.and addrMask :=
    (modifyEventMemory_wordAt m 0xc0 (by decide)).trans (currencyMem1.trans modWord1)
  have mapped0 : postKey0 = key0 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0) = _
    rw [payer, event0]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency0
  have mapped1 : postKey1 = key1 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0) = _
    rw [payer, event1]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency1
  have old0 : tget checkpoints C postKey0 = 0 := by
    rw [mapped0]
    exact empty0
  have checkpoint1 : tget checkpoints C postKey1 = 0 := by
    rw [mapped1]
    exact empty1
  have old1 : tget first C postKey1 = 0 := by
    have unchanged := (equalFees_postedWords (key0 := postKey0) (key1 := postKey1)
      (high := high) (low := 0) checkpoints C
      (fun eq => keys (mapped0.symm.trans (eq.trans mapped1)))
      (fun eq => keyCount0 (mapped0.symm.trans eq)) (fun eq => keyCount1 (mapped1.symm.trans eq))
      old0 checkpoint1 countEmpty).2.1
    change tget (accountDeltaWorld first C postKey1 0) C postKey1 = 0 at unchanged
    have zeroPosting : accountDeltaWorld first C postKey1 0 = first := by
      unfold accountDeltaWorld
      exact ite_eq_left (show (0 : U256) = 0 from rfl)
    exact Eq.mp (congrArg (fun w : World => tget w C postKey1 = 0) zeroPosting) unchanged
  obtain ⟨_, running, out, G', meter, sub, trail, entered', ⟨modRun⟩, _, _, _, _, _, settled⟩ :=
    PoolManager.GasModify.modifyZero_successfulCall (f := child) (a := managerWord.toAddress)
      rfl rfl notPrecompile childReq facts zeroDelta disabled enough live fits0 fits1
      (fun _ => zeroCallback_signedGuard old0 high) (fun _ => zeroCallback_signedGuard old1 low)
  cases entered.symm.trans entered'
  cases Frame.Run.exit_unique run modRun
  exact ⟨_, meter, sub, trail, settled⟩

/-- **The zero-amount removal returns in the world its lets compute.** At the removal `CALL` of a
zero-amount request's callback frame, with the premises `Lp.withdrawalUntil_zero_finishesCounted`
has there and the accounting conditions `Lp.ZeroModifyContinuation`, any run of the entered
modification child ends, once settled, as `Lp.ZeroModifyReturns` says. -/
theorem Lp.zeroModify_returns {W : World} {a : Address} {t : U256} {recipient : Address}
    {site : Frame.Running} {access G g g0 g1 d0 d1 : Nat}
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    {M : Nat} (within : Lp.ModifyWithin W a t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (callbackFloor : except64th (except64th (G - 4258) - 1190) ≤ g)
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.vals W a t 0))
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.vals W a t 0) site.state.machine.gasLeft access
    except64th (g - 21471) ≤ child.message.gas →
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t 0 →
    child.checkpoint.world = Lp.callbackWorld W a →
    Lp.ZeroModifyContinuation W a t site access g0 g1 d0 d1 →
    enter child = .run cr → Frame.Run cr (.exit raw) →
    Lp.ZeroModifyReturns W a t site access (raw >>= settle child) := by
  intro _ childFloor childCaller childRec childPacket childWorld inputs entered run
  exact Lp.zeroModifyBooks_returns hmgr quiet within (Lp.withdrawGasFloorAt_pairNeed _ 36600 hgas) callbackFloor siteStatic sitePacket request
    childFloor childCaller childRec childPacket childWorld inputs.books entered run

/-! ### Negative-liquidity and notified withdrawals -/

private theorem zero_sub_toU256 (x : Nat) : (0 : U256) - x.toU256 = intW (-(x : Int)) := by
  have h := (zero_sub_toBytes x).trans (PoolManager.intW_toBytes (-(x : Int))).symm
  exact (U256.toU256_toBytes _).symm.trans ((congrArg Bytes.toU256 h).trans (U256.toU256_toBytes _))

private theorem negativeInput_of_pos_small {x : Nat} (hx : 0 < x) (hsmall : x ≤ 2 ^ 127) :
    (U256.signextend 0xf ((0 : U256) - x.toU256)).toInt < 0 := by
  rw [zero_sub_toU256, signextend_intW128 (by omega) (by omega), toInt_intW (by omega) (by omega)]
  omega

private theorem c164A_valid_of_tick_bounds (z : TickIndex) (h1 : -887272 ≤ z.val)
    (h2 : z.val ≤ 887272) :
    U256.gtCheck (PoolManager.c164A (intW z.val)) (Bytes.toU256 [13, 137, 232]) = 0 := by
  have hT : PoolManager.c164T (intW z.val) = intW z.val := by
    unfold PoolManager.c164T
    rw [show Bytes.toU256 [2] = (0x2 : U256) from by decide, signextend_intW]
  have hEncT : Jaune.WordRepresentation.encode (intW z.val) = BitVec.ofInt 256 z.val := by
    have h : (Jaune.WordRepresentation.encode (intW z.val)).toInt = z.val :=
      (WordBits.toInt_eq_encode _).symm.trans (toInt_intW_tick z)
    exact (BitVec.ofInt_toInt (x := Jaune.WordRepresentation.encode (intW z.val))).symm.trans
      (congrArg (BitVec.ofInt 256) h)
  have hEncM : Jaune.WordRepresentation.encode (PoolManager.c164M (intW z.val)) =
      (BitVec.ofInt 256 z.val).sshiftRight 255 := by
    unfold PoolManager.c164M
    rw [hT, show (Bytes.toU256 [255]).toNat = 255 from by decide, WordBits.encode_sar, hEncT]
  have hAbs : (PoolManager.c164A (intW z.val)).toNat = z.val.natAbs := by
    rw [← Jaune.WordRepresentation.encode_toNat]
    unfold PoolManager.c164A
    rw [WordBits.encode_xor, Jaune.WordRepresentation.encode_add, hT, hEncM, hEncT,
      BitVec.xor_comm]
    exact Blanc.CL.TickMath.absTick_toNat (by omega) (by omega)
  unfold U256.gtCheck
  rw [ite_eq_right]
  intro hlt
  change Bytes.toU256 [13, 137, 232] < PoolManager.c164A (intW z.val) at hlt
  rw [U256.lt_iff_toNat_lt_toNat, hAbs,
    show (Bytes.toU256 [13, 137, 232]).toNat = 887272 from by decide] at hlt
  omega

private theorem tickPrice_of_bounds (z : TickIndex) (h1 : -887272 ≤ z.val)
    (h2 : z.val ≤ 887272) :
    let p := Nat.toU256 (Blanc.CL.TickMath.sqrtPriceAtTick z.val)
    Blanc.CL.TickMath.getSqrtPriceAtTick ((intW z.val).toInt.bmod (2 ^ 24)) = some p.toNat ∧
      0 < p.toNat := by
  have hbmod : (intW z.val).toInt.bmod (2 ^ 24) = z.val := by
    rw [toInt_intW_tick]
    unfold Int.bmod
    dsimp only
    split <;> omega
  have hlt : Blanc.CL.TickMath.sqrtPriceAtTick z.val < 2 ^ 256 :=
    Nat.lt_trans (Blanc.CL.TickMath.sqrtPriceAtTick_lt_two_pow_160 h1 h2) (by decide)
  have hnat : (Nat.toU256 (Blanc.CL.TickMath.sqrtPriceAtTick z.val)).toNat =
      Blanc.CL.TickMath.sqrtPriceAtTick z.val :=
    U256.toNat_toU256_of_lt hlt
  refine ⟨?_, ?_⟩
  · rw [hbmod, hnat]
    exact Blanc.CL.TickMath.getSqrtPriceAtTick_some h1 h2
  · rw [hnat]
    exact Blanc.CL.TickMath.sqrtPriceAtTick_pos z.val

private theorem feesDeltaWord_toNat (a b : U256) :
    (PoolManager.feesDeltaWord a b).toNat = (a.toNat % 2 ^ 128) * 2 ^ 128 + b.toNat % 2 ^ 128 := by
  unfold PoolManager.feesDeltaWord
  rw [show (Bytes.toU256 [128]).toNat = 128 from by decide, U256.toNat_or, U256.toNat_shiftLeft,
    U256.toNat_and, Nat.and_comm, ← U256.toNat_and, PoolManager.toNat_and_mask128]
  have hshl : (a.toNat <<< 128) % 2 ^ 256 = (a.toNat % 2 ^ 128) * 2 ^ 128 := by
    rw [Nat.shiftLeft_eq]
    have hmul : 2 ^ 256 = 2 ^ 128 * 2 ^ 128 := by decide
    rw [hmul, Nat.mul_mod_mul_right]
  rw [hshl]
  have hb : b.toNat % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_lor, Nat.testBit_mul_two_pow]
  by_cases hi : 128 ≤ i
  · have hbf : (b.toNat % 2 ^ 128).testBit i = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hi))
    have hsum : ((a.toNat % 2 ^ 128) * 2 ^ 128 + b.toNat % 2 ^ 128).testBit i =
        (a.toNat % 2 ^ 128).testBit (i - 128) := by
      have hdiv : ((a.toNat % 2 ^ 128) * 2 ^ 128 + b.toNat % 2 ^ 128) / 2 ^ 128 =
          a.toNat % 2 ^ 128 := by omega
      have heq : ((a.toNat % 2 ^ 128) * 2 ^ 128 + b.toNat % 2 ^ 128).testBit i =
          ((a.toNat % 2 ^ 128) * 2 ^ 128 + b.toNat % 2 ^ 128).testBit (i - 128 + 128) :=
        congrArg _ (by omega)
      rw [heq, ← Nat.testBit_div_two_pow, hdiv]
    rw [decide_eq_true hi, Bool.true_and, hbf, Bool.or_false, hsum]
  · have hsum : ((a.toNat % 2 ^ 128) * 2 ^ 128 + b.toNat % 2 ^ 128).testBit i =
        (b.toNat % 2 ^ 128).testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hpow : 2 ^ 128 = 2 ^ i * 2 ^ (128 - i) := by
        rw [← Nat.pow_add, show i + (128 - i) = 128 by omega]
      have hrew : (a.toNat % 2 ^ 128) * 2 ^ 128 =
          2 ^ i * ((a.toNat % 2 ^ 128) * 2 ^ (128 - i)) := by
        rw [hpow, Nat.mul_left_comm]
      have hdiv : ((a.toNat % 2 ^ 128) * 2 ^ 128 + b.toNat % 2 ^ 128) / 2 ^ i =
          (a.toNat % 2 ^ 128) * 2 ^ (128 - i) + (b.toNat % 2 ^ 128) / 2 ^ i := by
        rw [hrew, Nat.mul_add_div (Nat.two_pow_pos i)]
      have heven : 2 ∣ 2 ^ (128 - i) := by
        have h1 : 1 ≤ 128 - i := by omega
        exact Nat.dvd_trans (by decide : 2 ∣ 2 ^ 1) (Nat.pow_dvd_pow 2 h1)
      rcases heven with ⟨k, hk⟩
      have hrew2 : (a.toNat % 2 ^ 128) * 2 ^ (128 - i) = 2 * ((a.toNat % 2 ^ 128) * k) := by
        rw [hk, Nat.mul_left_comm]
      rw [hdiv, hrew2, Nat.mul_add_mod]
    rw [decide_eq_false hi, Bool.false_and, Bool.false_or, hsum]

private theorem feesDeltaWord_low (a b : U256) :
    U256.signextend 0xf (PoolManager.feesDeltaWord a b) = U256.signextend 0xf b := by
  apply WordBits.U256.toInt_inj
  rw [U256.toInt_signextend, U256.toInt_signextend,
    show 2 ^ (8 * (Min.min (U256.toNat 0xf) 31 + 1)) = 2 ^ 128 from by decide +kernel,
    feesDeltaWord_toNat]
  unfold Int.bmod
  dsimp only
  have hmod : (((a.toNat % 2 ^ 128) * 2 ^ 128 + b.toNat % 2 ^ 128 : Nat) : Int) %
      ((2 ^ 128 : Nat) : Int) = (b.toNat : Int) % ((2 ^ 128 : Nat) : Int) := by
    omega
  rw [hmod]

private theorem feesDeltaWord_high (a b : U256) :
    (PoolManager.feesDeltaWord a b).arithmeticShiftRight 128 = U256.signextend 0xf a := by
  apply WordBits.U256.toInt_inj
  rw [WordBits.toInt_eq_encode, WordBits.encode_sar, BitVec.toInt_sshiftRight,
    ← WordBits.toInt_eq_encode, U256.toInt_signextend,
    show 2 ^ (8 * (Min.min (U256.toNat 0xf) 31 + 1)) = 2 ^ 128 from by decide +kernel]
  unfold U256.toInt Int.bmod
  rw [feesDeltaWord_toNat, Int.shiftRight_eq_div_pow]
  have ha : a.toNat % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  have hb : b.toNat % 2 ^ 128 < 2 ^ 128 := Nat.mod_lt _ (by decide)
  dsimp only
  split <;> split <;> omega

private theorem signextend128_of_bounds {y : U256} (h1 : -2 ^ 127 ≤ y.toInt)
    (h2 : y.toInt < 2 ^ 127) : U256.signextend 0xf y = y := by
  apply WordBits.U256.toInt_inj
  rw [U256.toInt_signextend,
    show 2 ^ (8 * (Min.min (U256.toNat 0xf) 31 + 1)) = 2 ^ 128 from by decide +kernel]
  have hy := U256.toNat_lt y
  unfold U256.toInt at h1 h2 ⊢
  unfold Int.bmod
  dsimp only
  split at h1 <;> split at h2 <;> split <;> omega

private theorem signextend128_sar128 (w : U256) :
    U256.signextend 0xf (w.arithmeticShiftRight 128) = w.arithmeticShiftRight 128 := by
  have hsar : (w.arithmeticShiftRight 128).toInt = w.toInt / ((2 ^ 128 : Nat) : Int) := by
    rw [WordBits.toInt_eq_encode, WordBits.encode_sar, BitVec.toInt_sshiftRight,
      ← WordBits.toInt_eq_encode, Int.shiftRight_eq_div_pow]
  have hw := U256.toNat_lt w
  have hlo : -2 ^ 255 ≤ w.toInt := by unfold U256.toInt; split <;> omega
  have hhi : w.toInt < 2 ^ 255 := by unfold U256.toInt; split <;> omega
  exact signextend128_of_bounds (by rw [hsar]; omega) (by rw [hsar]; omega)

private theorem signextend128_idem (w : U256) :
    U256.signextend 0xf (U256.signextend 0xf w) = U256.signextend 0xf w := by
  have hto : (U256.signextend 0xf w).toInt = Int.bmod w.toNat (2 ^ 128) := by
    rw [U256.toInt_signextend,
      show 2 ^ (8 * (Min.min (U256.toNat 0xf) 31 + 1)) = 2 ^ 128 from by decide +kernel]
  have hb : -2 ^ 127 ≤ Int.bmod w.toNat (2 ^ 128) ∧ Int.bmod w.toNat (2 ^ 128) < 2 ^ 127 := by
    unfold Int.bmod; dsimp only; split <;> omega
  exact signextend128_of_bounds (by rw [hto]; exact hb.1) (by rw [hto]; exact hb.2)

private theorem getAmount0DeltaSigned_nonneg {a b : Nat} {d y : Int} (hd : d < 0)
    (h : Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned a b d = some y) : 0 ≤ y := by
  unfold Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned at h
  rw [ite_eq_left hd] at h
  cases h0 : Blanc.CL.SqrtPriceMath.getAmount0Delta a b d.natAbs false with
  | none => rw [h0, Option.bind_none] at h; cases h
  | some n =>
    rw [h0, Option.bind_some] at h
    obtain ⟨rfl, _⟩ := Blanc.CL.toInt256_some h
    exact Int.natCast_nonneg n

private theorem getAmount1DeltaSigned_nonneg {a b : Nat} {d y : Int} (hd : d < 0)
    (h : Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned a b d = some y) : 0 ≤ y := by
  unfold Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned at h
  rw [ite_eq_left hd] at h
  cases h1 : Blanc.CL.SqrtPriceMath.getAmount1Delta a b d.natAbs false with
  | none => rw [h1, Option.bind_none] at h; cases h
  | some n =>
    rw [h1, Option.bind_some] at h
    obtain ⟨rfl, _⟩ := Blanc.CL.toInt256_some h
    exact Int.natCast_nonneg n

private theorem sltCheck_zero_of_nonneg {w : U256} (h : 0 ≤ w.toInt) :
    U256.sltCheck w 0 = 0 := by
  rw [WordBits.sltCheck_eq, show (0 : U256).toInt = 0 from rfl, ite_eq_right (by omega)]

private theorem nonneg_signextend128_of_toInt128 {w : U256} (hnn : 0 ≤ w.toInt)
    (h128 : Blanc.CL.toInt128 w.toInt = some w.toInt) :
    0 ≤ (U256.signextend 0xf w).toInt := by
  obtain ⟨_, hin⟩ := Blanc.CL.toInt128_some h128
  unfold Blanc.CL.InI at hin
  rw [signextend128_of_bounds (by omega) (by omega)]
  exact hnn

/-- **The callback's packed difference is the principal word.** For the joined delta of a
principal and a fees word whose half-sums fit, the deployed callback's packed difference of the
delta and the fees (upper half shifted, lower half masked) is the principal word, its halves fit,
and neither half is negative when the principal's are not. -/
theorem joinDeltaWord_sub_fees_facts {principal fees : U256}
    (highFits : U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128)
    (lowFits : U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees)
    (hP0 : 0 ≤ (principal.arithmeticShiftRight 128).toInt)
    (hP1 : 0 ≤ (U256.signextend 0xf principal).toInt) :
    let delta := PoolManager.joinDeltaWord principal fees
    let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
    let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
    let packed := U256.or (upperDiff <<< (128 : Nat))
      (U256.and 0xffffffffffffffffffffffffffffffff lowerDiff)
    U256.signextend 0xf upperDiff = upperDiff ∧
      U256.signextend 0xf lowerDiff = lowerDiff ∧
      packed = principal ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 := by
  intro delta upperDiff lowerDiff packed
  have hshift : (Bytes.toU256 [128]).toNat = 128 := by decide
  have h15 : Bytes.toU256 [15] = (0xf : U256) := by decide
  have hMask : (0xffffffffffffffffffffffffffffffff : U256) = PoolManager.mask128W := by decide
  have hHigh : delta.arithmeticShiftRight 128 =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 := by
    change (PoolManager.feesDeltaWord
      (principal.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
        fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat)
      ((Bytes.toU256 [15]).signextend principal + (Bytes.toU256 [15]).signextend fees)).arithmeticShiftRight 128 = _
    rw [feesDeltaWord_high, hshift, highFits]
  have hLow : U256.signextend 0xf delta =
      U256.signextend 0xf principal + U256.signextend 0xf fees := by
    change U256.signextend 0xf (PoolManager.feesDeltaWord
      (principal.arithmeticShiftRight (Bytes.toU256 [128]).toNat +
        fees.arithmeticShiftRight (Bytes.toU256 [128]).toNat)
      ((Bytes.toU256 [15]).signextend principal + (Bytes.toU256 [15]).signextend fees)) = _
    rw [feesDeltaWord_low, h15, lowFits]
  have addSubCancel (x y : U256) : (x + y) - y = x := by
    apply U256.toNat_inj
    rw [U256.toNat_sub, U256.toNat_add, Nat.lowBits_eq, Nat.lowBits_eq]
    have hx := U256.toNat_lt x
    have hy := U256.toNat_lt y
    omega
  have hUpper : upperDiff = principal.arithmeticShiftRight 128 := by
    dsimp only [upperDiff]
    rw [hHigh, addSubCancel]
  have hLower : lowerDiff = U256.signextend 0xf principal := by
    dsimp only [lowerDiff]
    rw [hLow, addSubCancel]
  have hPacked : packed = principal := by
    dsimp only [packed]
    rw [hUpper, hLower, hMask, ← hshift]
    exact PoolManager.GasModify.feesDeltaWord_roundtrip principal
  refine ⟨?_, ?_, hPacked, ?_, ?_⟩
  · rw [hUpper]; exact signextend128_sar128 principal
  · rw [hLower]; exact signextend128_idem principal
  · rw [hPacked, signextend128_sar128]
    exact sltCheck_zero_of_nonneg hP0
  · rw [hPacked, signextend128_idem]
    exact sltCheck_zero_of_nonneg hP1

private theorem sstoreWorld_state_preserves (W : World) (k v : U256) :
    (∀ b : Address, ((sstoreWorld W manager k v).state.get b).code = (W.state.get b).code) ∧
      (sstoreWorld W manager k v).state.get Posm.addr = W.state.get Posm.addr := by
  refine ⟨fun b => ?_, ?_⟩
  · unfold sstoreWorld
    dsimp only
    by_cases h : manager = b
    · subst h
      rw [State.setStorageValue_get_self]
    · rw [State.setStorageValue_get_ne _ h]
  · unfold sstoreWorld
    dsimp only
    exact State.setStorageValue_get_ne W.state (by decide +kernel : manager ≠ Posm.addr) k v

private theorem if_world_state (p : Prop) [Decidable p] (W1 W2 W : World)
    (h1 : W1.state = W.state) (h2 : W2.state = W.state) :
    (if p then W1 else W2).state = W.state := by
  by_cases hp : p
  · exact (congrArg World.state (ite_eq_left hp)).trans h1
  · exact (congrArg World.state (ite_eq_right hp)).trans h2

private theorem if_world_preserves (p : Prop) [Decidable p] (W1 W2 W : World)
    (h1 : (∀ b : Address, (W1.state.get b).code = (W.state.get b).code) ∧
      W1.state.get Posm.addr = W.state.get Posm.addr)
    (h2 : (∀ b : Address, (W2.state.get b).code = (W.state.get b).code) ∧
      W2.state.get Posm.addr = W.state.get Posm.addr) :
    (∀ b : Address, ((if p then W1 else W2).state.get b).code = (W.state.get b).code) ∧
      (if p then W1 else W2).state.get Posm.addr = W.state.get Posm.addr := by
  by_cases hp : p
  · rw [ite_eq_left hp]; exact h1
  · rw [ite_eq_right hp]; exact h2

private theorem tstoreWorld_state (W : World) (a : Address) (k v : U256) :
    (tstoreWorld W a k v).state = W.state := rfl

private theorem accountDeltaWorld_state (W : World) (ctx : CallContext) (key signed : U256) :
    (accountDeltaWorld W ctx key signed).state = W.state := by
  let old := tget W ctx key
  let sum := old + signed
  let posted := tstoreWorld W ctx.recipient key sum
  let count := tget posted ctx PoolManager.countSlotU256
  change (if signed = 0 then W else
    if sum = 0 then tstoreWorld posted ctx.recipient PoolManager.countSlotU256 (count + U256.max)
    else if old = 0 then tstoreWorld posted ctx.recipient PoolManager.countSlotU256 (count + 1)
    else posted).state = W.state
  have hp : posted.state = W.state := tstoreWorld_state W ctx.recipient key sum
  exact if_world_state (signed = 0) W _ W rfl
    (if_world_state (sum = 0) (tstoreWorld posted ctx.recipient PoolManager.countSlotU256 (count + U256.max))
      _ W ((tstoreWorld_state posted _ _ _).trans hp)
      (if_world_state (old = 0) (tstoreWorld posted ctx.recipient PoolManager.countSlotU256 (count + 1))
        posted W ((tstoreWorld_state posted _ _ _).trans hp) hp))

private theorem tickFlagsWorld_state_preserves (W : World) (ctx : CallContext)
    (hrec : ctx.recipient = manager) :
    (∀ b : Address, ((tickFlagsWorld W ctx).state.get b).code = (W.state.get b).code) ∧
      (tickFlagsWorld W ctx).state.get Posm.addr = W.state.get Posm.addr := by
  have hStep : ∀ (U : World) (k v : U256),
      (∀ b : Address, ((sstoreWorld U ctx.recipient k v).state.get b).code = (U.state.get b).code) ∧
        (sstoreWorld U ctx.recipient k v).state.get Posm.addr = U.state.get Posm.addr := by
    intro U k v
    rw [hrec]
    exact sstoreWorld_state_preserves U k v
  have hFlip : ∀ (U : World) (bm tk sp : U256),
      (∀ b : Address, ((flipTickWorld U ctx bm tk sp).state.get b).code = (U.state.get b).code) ∧
        (flipTickWorld U ctx bm tk sp).state.get Posm.addr = U.state.get Posm.addr := by
    intro U bm tk sp
    unfold flipTickWorld
    exact hStep U _ _
  have hWT : (∀ b : Address, ((worldTicks W ctx).state.get b).code = (W.state.get b).code) ∧
      (worldTicks W ctx).state.get Posm.addr = W.state.get Posm.addr := by
    unfold worldTicks worldLower
    refine ⟨fun b => ((hStep _ _ _).1 b).trans ((hStep _ _ _).1 b),
      (hStep _ _ _).2.trans (hStep _ _ _).2⟩
  let base := poolSlot ctx + 5
  let spacing := U256.signextend 2 (U256.signextend 2 (cw ctx 0x64))
  let initial := worldTicks W ctx
  let lower := if U256.eqCheck (lowerSame W ctx) 0 = 0 then initial
    else flipTickWorld initial ctx base (U256.signextend 2 (cw ctx 0xa4)) spacing
  have hLower : (∀ b : Address, (lower.state.get b).code = (W.state.get b).code) ∧
      lower.state.get Posm.addr = W.state.get Posm.addr := by
    have hf := hFlip initial base (U256.signextend 2 (cw ctx 0xa4)) spacing
    exact if_world_preserves (U256.eqCheck (lowerSame W ctx) 0 = 0) initial _ W hWT
      ⟨fun b => (hf.1 b).trans (hWT.1 b), hf.2.trans hWT.2⟩
  have hf2 := hFlip lower base (U256.signextend 2 (cw ctx 0xc4)) spacing
  exact if_world_preserves (U256.eqCheck (upperSame W ctx) 0 = 0) lower _ W hLower
    ⟨fun b => (hf2.1 b).trans (hLower.1 b), hf2.2.trans hLower.2⟩

private theorem positionCheckpointWorld_state_preserves (W : World) (slot in0 in1 : U256) :
    (∀ b : Address, ((positionCheckpointWorld W manager slot in0 in1).state.get b).code =
        (W.state.get b).code) ∧
      (positionCheckpointWorld W manager slot in0 in1).state.get Posm.addr = W.state.get Posm.addr := by
  unfold positionCheckpointWorld
  have h1 := sstoreWorld_state_preserves W (slot + 1) in0
  have h2 := sstoreWorld_state_preserves (sstoreWorld W manager (slot + 1) in0) (slot + 2) in1
  exact ⟨fun b => (h2.1 b).trans (h1.1 b), h2.2.trans h1.2⟩

private theorem clearTickWorld_state_preserves (W : World) (key : U256) :
    (∀ b : Address, ((clearTickWorld W manager key).state.get b).code = (W.state.get b).code) ∧
      (clearTickWorld W manager key).state.get Posm.addr = W.state.get Posm.addr := by
  unfold clearTickWorld
  have h1 := sstoreWorld_state_preserves W key 0
  have h2 := sstoreWorld_state_preserves (sstoreWorld W manager key 0) (key + 1) 0
  have h3 := sstoreWorld_state_preserves
    (sstoreWorld (sstoreWorld W manager key 0) manager (key + 1) 0) (key + 2) 0
  exact ⟨fun b => (h3.1 b).trans ((h2.1 b).trans (h1.1 b)), h3.2.trans (h2.2.trans h1.2)⟩

/-! ### Writes of one account's words keep every other account

The world the ether send is checkpointed on is built from the removal's start world by the
manager's own writes: the walk names each (`sstoreWorld` and `tstoreWorld` of the manager, the
tick updates and flips, the position's checkpoint, the cleared ticks, the delta postings, the
take's posting). Each keeps every account but the writer's (`Lp.OthersKept`), so a recipient other
than the manager keeps its account across all of them. -/

/-- **Every account but `a` is the same in `w'` as in `w`.** -/
def Lp.OthersKept (a : Address) (w w' : World) : Prop :=
  ∀ r, r ≠ a → w'.state.get r = w.state.get r

theorem Lp.OthersKept.refl (a : Address) (w : World) : Lp.OthersKept a w w := fun _ _ => rfl

theorem Lp.OthersKept.trans {a : Address} {w w' w'' : World} (h : Lp.OthersKept a w w')
    (h' : Lp.OthersKept a w' w'') : Lp.OthersKept a w w'' := fun r hr => (h' r hr).trans (h r hr)

theorem Lp.OthersKept.of_state {a : Address} {w w' : World} (h : w'.state = w.state) :
    Lp.OthersKept a w w' := fun _ _ => by rw [h]

theorem Lp.OthersKept.ite {a : Address} {w x y : World} {c : Prop} [Decidable c]
    (hx : Lp.OthersKept a w x) (hy : Lp.OthersKept a w y) :
    Lp.OthersKept a w (if c then x else y) := by
  split
  · exact hx
  · exact hy

theorem Lp.othersKept_sstoreWorld (w : World) (a : Address) (k v : U256) :
    Lp.OthersKept a w (sstoreWorld w a k v) := fun _ hr =>
  State.setStorageValue_get_ne _ (Ne.symm hr) k v

theorem Lp.othersKept_tstoreWorld (w : World) (a b : Address) (k v : U256) :
    Lp.OthersKept a w (tstoreWorld w b k v) := Lp.OthersKept.of_state rfl

theorem Lp.othersKept_takePostedWorld (w : World) (a b : Address) (key : U256) :
    Lp.OthersKept a w (PoolManager.GasUnlock.takePostedWorld w b key) := by
  unfold PoolManager.GasUnlock.takePostedWorld
  exact (Lp.othersKept_tstoreWorld _ _ _ _ _).trans (Lp.othersKept_tstoreWorld _ _ _ _ _)

theorem Lp.othersKept_callbackWorld (w : World) (a b : Address) :
    Lp.OthersKept a w (Lp.callbackWorld w b) := Lp.OthersKept.of_state rfl

theorem Lp.othersKept_flipTickWorld (w : World) (ctx : CallContext) (base tick spacing : U256) :
    Lp.OthersKept ctx.recipient w (PoolManager.GasModify.flipTickWorld w ctx base tick spacing) :=
  Lp.othersKept_sstoreWorld _ _ _ _

theorem Lp.othersKept_tickFlagsWorld (w : World) (ctx : CallContext) :
    Lp.OthersKept ctx.recipient w (PoolManager.GasModify.tickFlagsWorld w ctx) := by
  have ticks : Lp.OthersKept ctx.recipient w (PoolManager.GasModify.worldTicks w ctx) :=
    (Lp.othersKept_sstoreWorld _ _ _ _).trans (Lp.othersKept_sstoreWorld _ _ _ _)
  unfold PoolManager.GasModify.tickFlagsWorld
  dsimp only
  split
  · split
    · exact ticks
    · exact ticks.trans (Lp.othersKept_flipTickWorld _ _ _ _ _)
  · refine Lp.OthersKept.trans ?_ (Lp.othersKept_flipTickWorld _ _ _ _ _)
    split
    · exact ticks
    · exact ticks.trans (Lp.othersKept_flipTickWorld _ _ _ _ _)

theorem Lp.othersKept_positionCheckpointWorld (w : World) (a : Address) (slot in0 in1 : U256) :
    Lp.OthersKept a w (PoolManager.GasModify.positionCheckpointWorld w a slot in0 in1) :=
  (Lp.othersKept_sstoreWorld _ _ _ _).trans (Lp.othersKept_sstoreWorld _ _ _ _)

theorem Lp.othersKept_clearTickWorld (w : World) (a : Address) (key : U256) :
    Lp.OthersKept a w (PoolManager.GasModify.clearTickWorld w a key) :=
  ((Lp.othersKept_sstoreWorld _ _ _ _).trans (Lp.othersKept_sstoreWorld _ _ _ _)).trans
    (Lp.othersKept_sstoreWorld _ _ _ _)

theorem Lp.othersKept_accountDeltaWorld (w : World) (ctx : CallContext) (key signed : U256) (a : Address) :
    Lp.OthersKept a w (PoolManager.GasModify.accountDeltaWorld w ctx key signed) := by
  unfold PoolManager.GasModify.accountDeltaWorld PoolManager.GasModify.accountDeltaCountWorld
  dsimp only
  split
  · exact Lp.OthersKept.refl _ _
  · split
    · exact (Lp.othersKept_tstoreWorld _ _ _ _ _).trans (Lp.othersKept_tstoreWorld _ _ _ _ _)
    · split
      · exact (Lp.othersKept_tstoreWorld _ _ _ _ _).trans (Lp.othersKept_tstoreWorld _ _ _ _ _)
      · exact Lp.othersKept_tstoreWorld _ _ _ _ _

/-- **The removal's writes keep every account but the manager's**: the world the walk names for
the removal's return (`w2`) has every other account as the world the child starts in. -/
private theorem modifyNegative_othersKept (W : World) (ctx : CallContext)
    (hrec : ctx.recipient = manager)
    (slot packed growth0 growth1 base lo up lower upper tick liquidityKey liquidityWord
      key0 key1 high low : U256) :
    let tickWorld := tickFlagsWorld W ctx
    let written := sstoreWorld tickWorld ctx.recipient slot packed
    let checkpoints := positionCheckpointWorld written ctx.recipient slot growth0 growth1
    let W1 := if lower = 0 then checkpoints
      else clearTickWorld checkpoints ctx.recipient (PoolManager.tickSlot base lo)
    let W2 := if upper = 0 then W1
      else clearTickWorld W1 ctx.recipient (PoolManager.tickSlot base up)
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then sstoreWorld W2 ctx.recipient liquidityKey liquidityWord
      else W2
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    Lp.OthersKept manager W w2 := by
  intro tickWorld written checkpoints W1 W2 finalWorld w1 w2
  rw [← hrec]
  have hCp : Lp.OthersKept ctx.recipient W checkpoints :=
    ((Lp.othersKept_tickFlagsWorld W ctx).trans (Lp.othersKept_sstoreWorld _ _ _ _)).trans
      (Lp.othersKept_positionCheckpointWorld _ _ _ _ _)
  have hW1 : Lp.OthersKept ctx.recipient W W1 :=
    Lp.OthersKept.ite hCp (hCp.trans (Lp.othersKept_clearTickWorld _ _ _))
  have hW2 : Lp.OthersKept ctx.recipient W W2 :=
    Lp.OthersKept.ite hW1 (hW1.trans (Lp.othersKept_clearTickWorld _ _ _))
  have hF : Lp.OthersKept ctx.recipient W finalWorld :=
    Lp.OthersKept.ite hW2 (Lp.OthersKept.ite (hW2.trans (Lp.othersKept_sstoreWorld _ _ _ _)) hW2)
  exact (hF.trans (Lp.othersKept_accountDeltaWorld _ _ _ _ _)).trans
    (Lp.othersKept_accountDeltaWorld _ _ _ _ _)

private theorem modifyNegative_state_preserves (W : World) (ctx : CallContext)
    (hrec : ctx.recipient = manager)
    (slot packed growth0 growth1 base lo up lower upper tick liquidityKey liquidityWord
      key0 key1 high low : U256) :
    let tickWorld := tickFlagsWorld W ctx
    let written := sstoreWorld tickWorld ctx.recipient slot packed
    let checkpoints := positionCheckpointWorld written ctx.recipient slot growth0 growth1
    let W1 := if lower = 0 then checkpoints
      else clearTickWorld checkpoints ctx.recipient (PoolManager.tickSlot base lo)
    let W2 := if upper = 0 then W1
      else clearTickWorld W1 ctx.recipient (PoolManager.tickSlot base up)
    let finalWorld := if tick.toInt < lo.toInt then W2
      else if tick.toInt < up.toInt then sstoreWorld W2 ctx.recipient liquidityKey liquidityWord
      else W2
    let w1 := accountDeltaWorld finalWorld ctx key0 high
    let w2 := accountDeltaWorld w1 ctx key1 low
    (∀ b : Address, (w2.state.get b).code = (W.state.get b).code) ∧
      w2.state.get Posm.addr = W.state.get Posm.addr := by
  intro tickWorld written checkpoints W1 W2 finalWorld w1 w2
  have hTW := tickFlagsWorld_state_preserves W ctx hrec
  have hWr : (∀ b, (written.state.get b).code = (W.state.get b).code) ∧
      written.state.get Posm.addr = W.state.get Posm.addr := by
    have h := sstoreWorld_state_preserves tickWorld slot packed
    rw [← hrec] at h
    exact ⟨fun b => (h.1 b).trans (hTW.1 b), h.2.trans hTW.2⟩
  have hCp : (∀ b, (checkpoints.state.get b).code = (W.state.get b).code) ∧
      checkpoints.state.get Posm.addr = W.state.get Posm.addr := by
    have h := positionCheckpointWorld_state_preserves written slot growth0 growth1
    rw [← hrec] at h
    exact ⟨fun b => (h.1 b).trans (hWr.1 b), h.2.trans hWr.2⟩
  have hW1 : (∀ b, (W1.state.get b).code = (W.state.get b).code) ∧
      W1.state.get Posm.addr = W.state.get Posm.addr := by
    dsimp only [W1]
    split
    · exact hCp
    · have h := clearTickWorld_state_preserves checkpoints (PoolManager.tickSlot base lo)
      rw [← hrec] at h
      exact ⟨fun b => (h.1 b).trans (hCp.1 b), h.2.trans hCp.2⟩
  have hW2 : (∀ b, (W2.state.get b).code = (W.state.get b).code) ∧
      W2.state.get Posm.addr = W.state.get Posm.addr := by
    dsimp only [W2]
    split
    · exact hW1
    · have h := clearTickWorld_state_preserves W1 (PoolManager.tickSlot base up)
      rw [← hrec] at h
      exact ⟨fun b => (h.1 b).trans (hW1.1 b), h.2.trans hW1.2⟩
  have hFW : (∀ b, (finalWorld.state.get b).code = (W.state.get b).code) ∧
      finalWorld.state.get Posm.addr = W.state.get Posm.addr := by
    dsimp only [finalWorld]
    split
    · exact hW2
    · split
      · have h := sstoreWorld_state_preserves W2 liquidityKey liquidityWord
        rw [← hrec] at h
        exact ⟨fun b => (h.1 b).trans (hW2.1 b), h.2.trans hW2.2⟩
      · exact hW2
  have hState : w2.state = finalWorld.state :=
    (accountDeltaWorld_state w1 ctx key1 low).trans (accountDeltaWorld_state finalWorld ctx key0 high)
  rw [hState]
  exact hFW

/-- The token's subscriber address read by the bytecode equals `Lp.subscriber W t`. -/
theorem Lp.subscriber_eq (W : World) (ctx : CallContext) (t : U256)
    (hrec : ctx.recipient = Posm.addr) :
    (PositionManager.GasCallback.subscriberWord W ctx t).toAddress = Lp.subscriber W t := by
  unfold PositionManager.GasCallback.subscriberWord Lp.subscriber
  rw [hrec, Posm.sload_hash, Posm.tokenPre_eq, PoolManager.wordAddr_eq_toAddress]
  change (U256.and (Posm.word W (keccakTwoWords t 7)) addrMask).toAddress = _
  rw [and_mask160, toAddress_toU256]
  rfl

/-- Shared unnotified TAKE_PAIR continuation after a settled modification child. -/
def Lp.UnnotifiedTakePairTail (site : Frame.Running) (child : Frame)
    (after : World) (low : U256) (g0 g1 d0 d1 : Nat) : Prop :=
  let C := child.message.context
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  let key0 := currencyDeltaKey site.context currency0
  let key1 := currencyDeltaKey site.context currency1
  let selected := takePairRecipient site.context after (cw site.context 0x264)
  let count := fun world => tget world C PoolManager.countSlotU256
  let lowCredit := fun world => tget world C key1
  let posted0 := PoolManager.GasUnlock.takePostedWorld after managerWord.toAddress key0
  let posted1 := fun world => PoolManager.GasUnlock.takePostedWorld world managerWord.toAddress key1
  TakePairStage site.context after currency0 selected ∧
  (takePairCredit site.context after currency0 = 0 →
    TakePairStage site.context after currency1 selected) ∧
  (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call 0x2a0 0, false⟩ 0x3f52) →
    take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = after →
    takePairCredit site.context after currency0 ≠ 0 →
    TakePairTransferWithPostedWorld take (currency0.and addrMask) posted0 g0 d0
      (fun world => TakePairStage site.context world currency1 selected ∧
        count world = count posted0 ∧ lowCredit world = lowCredit posted0)) ∧
  (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call 0x2c0 0, false⟩ 0x3f52) →
    take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = low →
    count take.checkpoint.world = (if low = 0 then 0 else 1) →
    takePairCredit site.context take.checkpoint.world currency1 ≠ 0 →
    TakePairTransferWithPostedWorld take (currency1.and addrMask) (posted1 take.checkpoint.world)
      g1 d1 (fun world => count world = count (posted1 take.checkpoint.world)))

/-- Shared notified subscriber + TAKE_PAIR continuation after a settled modification child. -/
def Lp.NotifiedTakePairTail (site : Frame.Running) (child : Frame)
    (after : World) (low : U256) (g0 g1 gs d0 d1 ds : Nat) : Prop :=
  let C := child.message.context
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  let key0 := currencyDeltaKey site.context currency0
  let key1 := currencyDeltaKey site.context currency1
  let highCredit := fun world => tget world C key0
  let lowCredit := fun world => tget world C key1
  let count := fun world => tget world C PoolManager.countSlotU256
  ∀ cut subscriber, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3361 → step cut = .ok (.spawn subscriber ⟨.call 0 0, false⟩ 0x3362) →
    gs ≤ subscriber.message.gas →
    ds ≤ subscriber.message.context.depthLeft →
    subscriber.message.context.isStatic = false →
    ∃ running raw reply refund stateGas returned substate touches,
      enter subscriber = .run running ∧ Nonempty (Frame.Run running (.exit (.ok raw))) ∧
      settle subscriber raw = .ok (.success reply refund stateGas returned substate touches) ∧
      subscriber.message.gas ≤ refund + gs ∧
      (let selected := takePairRecipient site.context returned (cw site.context 0x264)
       let posted0 := PoolManager.GasUnlock.takePostedWorld returned managerWord.toAddress key0
       let posted1 := fun world => PoolManager.GasUnlock.takePostedWorld world managerWord.toAddress key1
       highCredit returned = highCredit after ∧ lowCredit returned = lowCredit after ∧
       count returned = count after ∧
       TakePairStage site.context returned currency0 selected ∧
       (takePairCredit site.context returned currency0 = 0 →
         TakePairStage site.context returned currency1 selected) ∧
       (∀ cut0 take, Nonempty (Frame.Run.Prefix site cut0) →
         cut0.pc = 0x3f51 → step cut0 = .ok (.spawn take ⟨.call 0x340 0, false⟩ 0x3f52) →
         take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = returned →
         takePairCredit site.context returned currency0 ≠ 0 →
         TakePairTransferWithPostedWorld take (currency0.and addrMask) posted0 g0 d0
           (fun world => TakePairStage site.context world currency1 selected ∧
             count world = count posted0 ∧ lowCredit world = lowCredit posted0)) ∧
       (∀ cut1 take, Nonempty (Frame.Run.Prefix site cut1) →
         cut1.pc = 0x3f51 → step cut1 = .ok (.spawn take ⟨.call 0x360 0, false⟩ 0x3f52) →
         take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = low →
         count take.checkpoint.world = (if low = 0 then 0 else 1) →
         takePairCredit site.context take.checkpoint.world currency1 ≠ 0 →
         TakePairTransferWithPostedWorld take (currency1.and addrMask) (posted1 take.checkpoint.world)
           g1 d1 (fun world => count world = count (posted1 take.checkpoint.world))))

/-- Core accounting conditions for an actual negative-liquidity modification CALL,
parameterized by the post-settlement callback tail. -/
def Lp.NegativeModifyCore (W : World) (a : Address) (t : U256) (x min0 min1 : Nat)
    (site : Frame.Running) (access : Nat)
    (tail : Frame → World → U256 → Nat → Prop) (o : Address := Posm.addr) : Prop :=
  let child := modifyChild site.context (Lp.callbackWorld W a o) site.state
    (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
  let C := child.message.context
  let V := child.checkpoint.world
  let d := U256.signextend 0xf (cw C 0xe4)
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let up := U256.signextend 2 (cw C 0xc4)
  let salt := cw C 0x104
  let slot := PoolManager.positionSlot base C.caller lo up salt
  let tickWorld := tickFlagsWorld V C
  let tickMemory := tickFlagsMemory V C
  let old := sget tickWorld C slot
  let liq := old.and PoolManager.mask128W
  let in0 := PoolManager.insideWord tickWorld C.recipient base lo up 1
  let in1 := PoolManager.insideWord tickWorld C.recipient base lo up 2
  let scratch := insideScratch (insideScratch tickMemory base lo) base up
  let m := positionLoadMemory (positionKeyMemory scratch C.caller lo up salt)
    (PoolManager.positionKey C.caller lo up salt) base
  let written := sstoreWorld tickWorld C.recipient slot
    (positionLiquidityStoreWord old (positionLiquiditySum old d))
  let spent := tickFlagsChargePriced V C + 297 +
    insideBranchReserve (insideCurrentTick tickWorld C base) lo up + 2365 + 3187
  let fees := PoolManager.feesDeltaWord
    (feeMulDivWord (in0 - sget written C (slot + 1)) liq)
    (feeMulDivWord (in1 - sget written C (slot + 2)) liq)
  let checkpoints := positionCheckpointWorld written C.recipient slot in0 in1
  let lower := m.wordAt 0x280
  let upper := m.wordAt 0x2c0
  let W1 := if lower = 0 then checkpoints
    else clearTickWorld checkpoints C.recipient (PoolManager.tickSlot base lo)
  let m1 := if lower = 0 then m else insideScratch m base lo
  let W2 := if upper = 0 then W1
    else clearTickWorld W1 C.recipient (PoolManager.tickSlot base up)
  let m2 := if upper = 0 then m1 else insideScratch m1 base up
  let lowerCost := if lower = 0 then 26 else 15161
  let upperCost := if upper = 0 then 20 else 15155
  let slot0 := sget W2 C base
  let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
  let sqrtP := slot0.and PoolManager.mask160W
  let key := PoolManager.poolLiquiditySlot (m2.wordAt 0x80)
  let current := sget W2 C key
  let new := positionLiquiditySum current d
  let pLo := Nat.toU256 (Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).lo.val)
  let pUp := Nat.toU256 (Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).hi.val)
  let finalWorld := if tick.toInt < lo.toInt then W2
    else if tick.toInt < up.toInt then
      sstoreWorld W2 C.recipient key (positionLiquidityStoreWord current new)
    else W2
  let routeCharge := if tick.toInt < lo.toInt then
      361 + PoolManager.amount0NegativeGas pLo pUp (U256.signextend 0xf d) +
        PoolManager.tickMathGas lo + PoolManager.tickMathGas up
    else if tick.toInt < up.toInt then
      6056 + PoolManager.tickMathGas up + PoolManager.tickMathGas lo +
        PoolManager.amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
    else 730 + PoolManager.tickMathGas lo + PoolManager.tickMathGas up
  let charge := lowerCost + upperCost + 15 + routeCharge
  let events := modifyEventMemory m2
  let key0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let key1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
  let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
  ∃ a0 a1 : U256,
    let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
      else if tick.toInt < up.toInt then PoolManager.feesDeltaWord a0 a1
      else PoolManager.mask128W.and a1
    let delta := PoolManager.joinDeltaWord principal fees
    let high := delta.arithmeticShiftRight 128
    let low := U256.signextend 0xf delta
    let w1 := accountDeltaWorld finalWorld C key0 high
    let w2 := accountDeltaWorld w1 C key1 low
    let old0 := tget finalWorld C key0
    let old1 := tget w1 C key1
    let finalCharge := spent + 44724 + charge + 3217 +
      accountDeltaGas old0 high + accountDeltaGas old1 low
    Lp.ModifyOwed W a t x C o ∧
    TickFacts V C ∧
    (U256.eqCheck (lowerSame V C) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw C 0xa4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw C 0x64)))) = 0) ∧
    (U256.eqCheck (upperSame V C) 0 ≠ 0 →
      (U256.signextend 2 (U256.signextend 2 (cw C 0xc4))).smod
        (U256.signextend 2 (U256.signextend 2 (U256.signextend 2 (cw C 0x64)))) = 0) ∧
    positionLiquiditySum old d >>> (128 : Nat) = 0 ∧
    (in0 - sget written C (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
    (in1 - sget written C (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
    (tick.toInt < lo.toInt →
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧ Blanc.CL.toInt128 a0.toInt = some a0.toInt) ∧
    (¬ tick.toInt < lo.toInt → tick.toInt < up.toInt →
      0 < sqrtP.toNat ∧
      Blanc.CL.SqrtPriceMath.getAmount0DeltaSigned sqrtP.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a0.toInt ∧
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat sqrtP.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧
      Blanc.CL.toInt128 a0.toInt = some a0.toInt ∧
      Blanc.CL.toInt128 a1.toInt = some a1.toInt ∧ new >>> (128 : Nat) = 0) ∧
    (¬ tick.toInt < lo.toInt → ¬ tick.toInt < up.toInt →
      Blanc.CL.SqrtPriceMath.getAmount1DeltaSigned pLo.toNat pUp.toNat (d.toInt.bmod (2 ^ 128)) =
        some a1.toInt ∧ Blanc.CL.toInt128 a1.toInt = some a1.toInt) ∧
    U256.signextend 0xf (principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128) =
      principal.arithmeticShiftRight 128 + fees.arithmeticShiftRight 128 ∧
    U256.signextend 0xf (U256.signextend 0xf principal + U256.signextend 0xf fees) =
      U256.signextend 0xf principal + U256.signextend 0xf fees ∧
    takeKey0 ≠ takeKey1 ∧ takeKey0 ≠ PoolManager.countSlotU256 ∧ takeKey1 ≠ PoolManager.countSlotU256 ∧
    tget V C takeKey0 = 0 ∧ tget V C takeKey1 = 0 ∧ tget V C PoolManager.countSlotU256 = 0 ∧
    tail child w2 low finalCharge

/-- Accounting and transfer conditions for an actual unnotified negative-liquidity modification CALL. -/
def Lp.NegativeModifyContinuation (W : World) (a : Address) (t : U256) (x : Nat)
    (site : Frame.Running) (access g0 g1 d0 d1 : Nat) : Prop :=
  Lp.NegativeModifyCore W a t x 0 0 site access
    (fun child w2 low _ => Lp.UnnotifiedTakePairTail site child w2 low g0 g1 d0 d1)

/-- Accounting, subscriber, and transfer conditions for an actual notified negative-liquidity
modification CALL. -/
def Lp.NegativeModifyNotifiedContinuation (W : World) (a : Address) (t : U256) (x : Nat)
    (site : Frame.Running) (access g0 g1 gs d0 d1 ds : Nat) : Prop :=
  Lp.NegativeModifyCore W a t x 0 0 site access
    (fun child w2 low _ => Lp.NotifiedTakePairTail site child w2 low g0 g1 gs d0 d1 ds)

/-- Accounting, subscriber, and transfer conditions for an actual notified zero-amount
modification CALL. -/
def Lp.ZeroModifyNotifiedContinuation (W : World) (a : Address) (t : U256)
    (site : Frame.Running) (access g0 g1 gs d0 d1 ds : Nat) : Prop :=
  let child := modifyChild site.context (Lp.callbackWorld W a) site.state
    (Lp.vals W a t 0) site.state.machine.gasLeft access
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let hi := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo hi (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo hi 1
  let growth1 := PoolManager.insideWord V C.recipient base lo hi 2
  let fees := PoolManager.feesDeltaWord
    (feeMulDivWord (growth0 - sget V C (slot + 1)) liq)
    (feeMulDivWord (growth1 - sget V C (slot + 2)) liq)
  let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let events := modifyEventMemory (freshZeroPositionMemory C)
  let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let checkpoints := positionCheckpointWorld V C.recipient slot growth0 growth1
  let first := accountDeltaWorld checkpoints C postKey0 high
  let final := accountDeltaWorld first C postKey1 low
  let key0 := currencyDeltaKey site.context (cw site.context 0x224)
  let key1 := currencyDeltaKey site.context (cw site.context 0x244)
  Lp.ModifyOwed W a t 0 C ∧ liq ≠ 0 ∧
  (growth0 - sget V C (slot + 1)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
  (growth1 - sget V C (slot + 2)).toNat * liq.toNat / 2 ^ 128 < 2 ^ 127 ∧
  key0 ≠ key1 ∧ key0 ≠ PoolManager.countSlotU256 ∧ key1 ≠ PoolManager.countSlotU256 ∧
  tget V C key0 = 0 ∧ tget V C key1 = 0 ∧ tget V C PoolManager.countSlotU256 = 0 ∧
  Lp.NotifiedTakePairTail site child final low g0 g1 gs d0 d1 ds

/-- `Lp.NegativeModifyCore` is monotone in its tail, read at the modification child it names. -/
theorem Lp.NegativeModifyCore.mono {W : World} {a : Address} {t : U256} {x : Nat} {min0 min1 : Nat}
    {site : Frame.Running} {access : Nat} {tail tail' : Frame → World → U256 → Nat → Prop}
    (core : Lp.NegativeModifyCore W a t x min0 min1 site access tail)
    (f : ∀ after low finalCharge,
      tail (modifyChild site.context (Lp.callbackWorld W a) site.state (Lp.valsWith W a t x min0 min1)
        site.state.machine.gasLeft access) after low finalCharge →
      tail' (modifyChild site.context (Lp.callbackWorld W a) site.state (Lp.valsWith W a t x min0 min1)
        site.state.machine.gasLeft access) after low finalCharge) :
    Lp.NegativeModifyCore W a t x min0 min1 site access tail' := by
  obtain ⟨a0, a1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    tl⟩ := core
  exact ⟨a0, a1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    f _ _ _ tl⟩

/-- **The settlement of the removal, keeping the walk's lets, with the fees word named, and every
account but the manager's kept.** As
`Lp.callback_negativeModify_settleKeep`, and the returned `fees` word is the core's fee word: the
fees accrued since the position's checkpoints, `PoolManager.feesDeltaWord` of the two growth
differences inside the range times the position's liquidity (the lets of `Lp.NegativeModifyCore`,
restated at the modification child the tail is read at).  Within the gas the branch needs: for a child given at least `M`
gas, `M` covering the priced prefix's costliest `78567` and the branch's need
(`negativeModifyBudget`), the receipt's charge is at most `M`. -/
theorem Lp.callback_negativeModify_settleKeepFeesQuietKept
    {W : World} {a o : Address} {t : U256} {x : Nat} {min0 min1 : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop} {M : Nat}
    (hx : 0 < x)
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (rules : WalkRules site.context.block.fork) :
    let child := modifyChild site.context (Lp.callbackWorld W a o) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller ≠ (Lp.poolKey W t).hooks →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a o →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    78567 ≤ M → M ≤ child.message.gas →
    negativeModifyBudget child.checkpoint.world child.message.context ≤ M →
    Lp.NegativeModifyCore (o := o) W a t x min0 min1 site access tail →
    Lp.NegativeModifyCore (o := o) W a t x min0 min1 site access fun child' after low finalCharge =>
      ∃ delta fees : U256, low = U256.signextend 0xf delta ∧
      (let C := child'.message.context
        let V := child'.checkpoint.world
        let d := U256.signextend 0xf (cw C 0xe4)
        let base := poolSlot C
        let lo := U256.signextend 2 (cw C 0xa4)
        let up := U256.signextend 2 (cw C 0xc4)
        let slot := PoolManager.positionSlot base C.caller lo up (cw C 0x104)
        let tickWorld := tickFlagsWorld V C
        let old := sget tickWorld C slot
        let liq := old.and PoolManager.mask128W
        let in0 := PoolManager.insideWord tickWorld C.recipient base lo up 1
        let in1 := PoolManager.insideWord tickWorld C.recipient base lo up 2
        let written := sstoreWorld tickWorld C.recipient slot
          (positionLiquidityStoreWord old (positionLiquiditySum old d))
        fees = PoolManager.feesDeltaWord
          (feeMulDivWord (in0 - sget written C (slot + 1)) liq)
          (feeMulDivWord (in1 - sget written C (slot + 2)) liq)) ∧
      let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
      let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
      let packed := U256.or (upperDiff <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff lowerDiff)
      let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
      let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
      PositionManager.GasCallback.NegativeModifyCallbackReceiptAt M site child' delta fees after finalCharge ∧
      ChildKeeps child' (CallView.CallsAre · []) ∧
      U256.signextend 0xf upperDiff = upperDiff ∧
      U256.signextend 0xf lowerDiff = lowerDiff ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 ∧
      takeKey0 ≠ takeKey1 ∧ takeKey0 ≠ PoolManager.countSlotU256 ∧
      takeKey1 ≠ PoolManager.countSlotU256 ∧
      (∀ b : Address, (after.state.get b).code = (W.state.get b).code) ∧
      after.state.get Posm.addr = W.state.get Posm.addr ∧
      Lp.OthersKept manager (Lp.callbackWorld W a o) after ∧
      tail child' after (U256.signextend 0xf delta) finalCharge := by
  intro child childCaller childRec childPacket childWorld spawned prefixGas enough budget core
  have installed : ((Lp.callbackWorld W a o).state.get managerWord.toAddress).code =
      PoolManager.code := by
    rw [Lp.callbackWorld_state W a o, managerWord_toAddress, PoolManager.code_eq_managerCode]
    exact hmgr
  unfold Lp.NegativeModifyCore at core
  let C := child.message.context
  let V := child.checkpoint.world
  let d := U256.signextend 0xf (cw C 0xe4)
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let up := U256.signextend 2 (cw C 0xc4)
  let salt := cw C 0x104
  let slot := PoolManager.positionSlot base C.caller lo up salt
  let tickWorld := tickFlagsWorld V C
  let tickMemory := tickFlagsMemory V C
  let old := sget tickWorld C slot
  let liq := old.and PoolManager.mask128W
  let in0 := PoolManager.insideWord tickWorld C.recipient base lo up 1
  let in1 := PoolManager.insideWord tickWorld C.recipient base lo up 2
  let scratch := insideScratch (insideScratch tickMemory base lo) base up
  let m := positionLoadMemory (positionKeyMemory scratch C.caller lo up salt)
    (PoolManager.positionKey C.caller lo up salt) base
  let written := sstoreWorld tickWorld C.recipient slot
    (positionLiquidityStoreWord old (positionLiquiditySum old d))
  let spent := tickFlagsChargePriced V C + 297 +
    insideBranchReserve (insideCurrentTick tickWorld C base) lo up + 2365 + 3187
  let fees := PoolManager.feesDeltaWord
    (feeMulDivWord (in0 - sget written C (slot + 1)) liq)
    (feeMulDivWord (in1 - sget written C (slot + 2)) liq)
  let checkpoints := positionCheckpointWorld written C.recipient slot in0 in1
  let lower := m.wordAt 0x280
  let upper := m.wordAt 0x2c0
  let W1 := if lower = 0 then checkpoints
    else clearTickWorld checkpoints C.recipient (PoolManager.tickSlot base lo)
  let m1 := if lower = 0 then m else insideScratch m base lo
  let W2 := if upper = 0 then W1
    else clearTickWorld W1 C.recipient (PoolManager.tickSlot base up)
  let m2 := if upper = 0 then m1 else insideScratch m1 base up
  let lowerCost := if lower = 0 then 26 else 15161
  let upperCost := if upper = 0 then 20 else 15155
  let slot0 := sget W2 C base
  let tick := U256.signextend 2 (slot0 >>> (160 : Nat))
  let sqrtP := slot0.and PoolManager.mask160W
  let key := PoolManager.poolLiquiditySlot (m2.wordAt 0x80)
  let current := sget W2 C key
  let new := positionLiquiditySum current d
  let pLo := Nat.toU256 (Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).lo.val)
  let pUp := Nat.toU256 (Blanc.CL.TickMath.sqrtPriceAtTick (Lp.position W t).hi.val)
  let finalWorld := if tick.toInt < lo.toInt then W2
    else if tick.toInt < up.toInt then
      sstoreWorld W2 C.recipient key (positionLiquidityStoreWord current new)
    else W2
  let routeCharge := if tick.toInt < lo.toInt then
      361 + PoolManager.amount0NegativeGas pLo pUp (U256.signextend 0xf d) +
        PoolManager.tickMathGas lo + PoolManager.tickMathGas up
    else if tick.toInt < up.toInt then
      6056 + PoolManager.tickMathGas up + PoolManager.tickMathGas lo +
        PoolManager.amount0NegativeGas sqrtP pUp (U256.signextend 0xf d)
    else 730 + PoolManager.tickMathGas lo + PoolManager.tickMathGas up
  let charge := lowerCost + upperCost + 15 + routeCharge
  let events := modifyEventMemory m2
  let key0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let key1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  let takeKey0 := currencyDeltaKey site.context currency0
  let takeKey1 := currencyDeltaKey site.context currency1
  obtain ⟨a0, a1, owed, ticks, lowerAligned, upperAligned, positionFits, fits0, fits1,
      belowMath, insideMath, aboveMath, highFits, lowFits, keys, keyCount0, keyCount1,
      empty0, empty1, countEmpty, tailGoal⟩ := core
  let principal := if tick.toInt < lo.toInt then a0 <<< (Bytes.toU256 [0x80]).toNat
    else if tick.toInt < up.toInt then PoolManager.feesDeltaWord a0 a1
    else PoolManager.mask128W.and a1
  let delta := PoolManager.joinDeltaWord principal fees
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let w1 := accountDeltaWorld finalWorld C key0 high
  let w2 := accountDeltaWorld w1 C key1 low
  let old0 := tget finalWorld C key0
  let old1 := tget w1 C key1
  let finalCharge := spent + 44724 + charge + 3217 +
    accountDeltaGas old0 high + accountDeltaGas old1 low
  have negIn : (U256.signextend 0xf (0 - (Lp.valsWith W a t x min0 min1).x)).toInt < 0 :=
    negativeInput_of_pos_small hx owed.small
  have facts : Facts V C :=
    Eq.mpr (congrArg (fun w => Facts w C) childWorld)
      (Lp.modify_facts (ctx := C) W a t x childPacket childCaller childRec quiet owed)
  have hookWord : cw C 0x84 = (Lp.poolKey W t).hooks.toU256 :=
    Lp.modify_cw W t x childPacket 0x84 4 _ (by decide +kernel) rfl
  have disabled : ((cw C 0x84).and PoolManager.mask160W).and 0x100 = 0 := by
    rw [hookWord, show PoolManager.mask160W = addrMask by decide +kernel, and_mask160_addr]
    exact zeroCallback_afterHookDisabled _ quiet.2
  have loEq : lo = intW (Lp.position W t).lo.val := by
    dsimp only [lo]
    rw [Lp.modify_cw W t x childPacket 0xa4 5 _ rfl rfl, signextend_intW]
  have upEq : up = intW (Lp.position W t).hi.val := by
    dsimp only [up]
    rw [Lp.modify_cw W t x childPacket 0xc4 6 _ rfl rfl, signextend_intW]
  have loHi : (Lp.position W t).lo.val ≤ 887272 := le_trans (le_of_lt owed.ordered) owed.hiMax
  have upLo : -887272 ≤ (Lp.position W t).hi.val := le_trans owed.loMin (le_of_lt owed.ordered)
  have loValid : U256.gtCheck (PoolManager.c164A lo) (Bytes.toU256 [13, 137, 232]) = 0 := by
    rw [loEq]
    exact c164A_valid_of_tick_bounds _ owed.loMin loHi
  have upValid : U256.gtCheck (PoolManager.c164A up) (Bytes.toU256 [13, 137, 232]) = 0 := by
    rw [upEq]
    exact c164A_valid_of_tick_bounds _ upLo owed.hiMax
  obtain ⟨loPrice, pLoPos⟩ := tickPrice_of_bounds (Lp.position W t).lo owed.loMin loHi
  obtain ⟨upPrice, pUpPos⟩ := tickPrice_of_bounds (Lp.position W t).hi upLo owed.hiMax
  have loPrice' : Blanc.CL.TickMath.getSqrtPriceAtTick (lo.toInt.bmod (2 ^ 24)) = some pLo.toNat := by
    rw [loEq]; exact loPrice
  have upPrice' : Blanc.CL.TickMath.getSqrtPriceAtTick (up.toInt.bmod (2 ^ 24)) = some pUp.toNat := by
    rw [upEq]; exact upPrice
  have callbackWord0 : currency0 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_wordWith t x min0 min1 _ _ recipient 0x224 17 _ rfl rfl
  have callbackWord1 : currency1 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_wordWith t x min0 min1 _ _ recipient 0x244 18 _ rfl rfl
  have modWord0 : cw C 0x4 = currency0.and addrMask := by
    rw [callbackWord0, and_mask160_addr]
    exact Lp.modify_cw W t x childPacket 0x4 0 _ rfl rfl
  have modWord1 : cw C 0x24 = currency1.and addrMask := by
    rw [callbackWord1, and_mask160_addr]
    exact Lp.modify_cw W t x childPacket 0x24 1 _ rfl rfl
  have sameMemory : positionFeeEntryMemory C tickMemory = m := rfl
  obtain ⟨memorySize, _, _, _, _, word0, word1⟩ := positionFeeMemory_facts V C true
  have memoryPaid : m.size = 864 :=
    Eq.mp (congrArg (fun mem : Memory => mem.size = 864) sameMemory) memorySize
  have mWord0 : m.wordAt 0xa0 = currency0.and addrMask :=
    (Eq.mp (congrArg (fun mem : Memory => mem.wordAt 0xa0 = cw C 0x4) sameMemory) word0).trans modWord0
  have mWord1 : m.wordAt 0xc0 = currency1.and addrMask :=
    (Eq.mp (congrArg (fun mem : Memory => mem.wordAt 0xc0 = cw C 0x24) sameMemory) word1).trans modWord1
  obtain ⟨_, keeps⟩ := clearTicks_memory_keeps (m := m) base lo up memoryPaid
  change ∀ i : Nat, 64 ≤ i → m2.wordAt i = m.wordAt i at keeps
  have event0 : events.wordAt 0xa0 = currency0.and addrMask :=
    (modifyEventMemory_wordAt m2 0xa0 (by decide)).trans ((keeps 0xa0 (by decide)).trans mWord0)
  have event1 : events.wordAt 0xc0 = currency1.and addrMask :=
    (modifyEventMemory_wordAt m2 0xc0 (by decide)).trans ((keeps 0xc0 (by decide)).trans mWord1)
  have payer : C.caller = site.context.recipient := rfl
  have mapped0 : key0 = takeKey0 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0) = _
    rw [payer, event0]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency0
  have mapped1 : key1 = takeKey1 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0) = _
    rw [payer, event1]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency1
  have preserved : finalWorld.transientStorage = V.transientStorage :=
    modifyNegative_storagePrefix_transientStorage V C slot
      (positionLiquidityStoreWord old (positionLiquiditySum old d)) in0 in1 base lo up lower upper
      tick key (positionLiquidityStoreWord current new)
  have beforePost (k : U256) : tget finalWorld C k = tget V C k :=
    congrArg (fun rows : TransientStorage => (rows.getD C.recipient .empty).get k) preserved
  have hOld0 : old0 = 0 :=
    (beforePost key0).trans ((congrArg (tget V C) mapped0).trans empty0)
  have hFinal1 : tget finalWorld C key1 = 0 :=
    (beforePost key1).trans ((congrArg (tget V C) mapped1).trans empty1)
  have hFinalCount : tget finalWorld C PoolManager.countSlotU256 = 0 :=
    (beforePost _).trans countEmpty
  have hOld1 : old1 = 0 := by
    have unchanged := (equalFees_postedWords (key0 := key0) (key1 := key1)
      (high := high) (low := 0) finalWorld C
      (fun eq => keys (mapped0.symm.trans (eq.trans mapped1)))
      (fun eq => keyCount0 (mapped0.symm.trans eq))
      (fun eq => keyCount1 (mapped1.symm.trans eq))
      hOld0 hFinal1 hFinalCount).2.1
    change tget (accountDeltaWorld w1 C key1 0) C key1 = 0 at unchanged
    have zeroPosting : accountDeltaWorld w1 C key1 0 = w1 := by
      unfold accountDeltaWorld
      exact ite_eq_left (show (0 : U256) = 0 from rfl)
    exact Eq.mp (congrArg (fun w : World => tget w C key1 = 0) zeroPosting) unchanged
  have receipt :=
    PositionManager.GasCallback.callback_negativeModify_settlesWithCreditsKeepsAt
      (r := site) (v := Lp.valsWith W a t x min0 min1) (before := Lp.callbackWorld W a o)
      (L := site.state.machine.gasLeft) (acc := access)
      (pLo := pLo) (pUp := pUp) (a0 := a0) (a1 := a1)
      rules siteStatic installed negIn spawned facts ticks lowerAligned upperAligned disabled
      prefixGas enough budget positionFits loValid upValid loPrice' upPrice' fits0 fits1
      (fun h => ⟨lt_min pLoPos pUpPos, belowMath h⟩)
      (fun h1 h2 =>
        let ⟨hsp, hrest⟩ := insideMath h1 h2
        ⟨lt_min hsp pUpPos, hrest⟩)
      aboveMath highFits lowFits
      (fun _ => zeroCallback_signedGuard hOld0 high)
      (fun _ => zeroCallback_signedGuard hOld1 low)
      modWord0 modWord1 keys keyCount0 keyCount1 empty0 empty1 countEmpty
  have hdNeg : d.toInt.bmod (2 ^ 128) < 0 := by
    have hdw : cw C 0xe4 = intW (-(x : Int)) :=
      Lp.modify_cw W t x childPacket 0xe4 7 _ rfl rfl
    have hdeq : d = intW (-(x : Int)) := by
      dsimp only [d]
      rw [hdw, signextend_intW128 (by have := owed.small; omega) (by omega)]
    rw [hdeq, toInt_intW (by have := owed.small; omega) (by omega)]
    unfold Int.bmod
    dsimp only
    have := owed.small
    split <;> omega
  have hPrincNonneg :
      0 ≤ (principal.arithmeticShiftRight 128).toInt ∧
        0 ≤ (U256.signextend 0xf principal).toInt := by
    dsimp only [principal]
    by_cases hlt1 : tick.toInt < lo.toInt
    · rw [ite_eq_left hlt1, ← PoolManager.feesDeltaWord_zero_right, feesDeltaWord_high,
        feesDeltaWord_low]
      obtain ⟨hm0, h128⟩ := belowMath hlt1
      refine ⟨nonneg_signextend128_of_toInt128 (getAmount0DeltaSigned_nonneg hdNeg hm0) h128, ?_⟩
      rw [show U256.signextend 0xf 0 = 0 from by decide]
      exact le_refl 0
    · rw [ite_eq_right hlt1]
      by_cases hlt2 : tick.toInt < up.toInt
      · rw [ite_eq_left hlt2, feesDeltaWord_high, feesDeltaWord_low]
        obtain ⟨_, hm0, hm1, h128_0, h128_1, _⟩ := insideMath hlt1 hlt2
        exact ⟨nonneg_signextend128_of_toInt128 (getAmount0DeltaSigned_nonneg hdNeg hm0) h128_0,
          nonneg_signextend128_of_toInt128 (getAmount1DeltaSigned_nonneg hdNeg hm1) h128_1⟩
      · rw [ite_eq_right hlt2, ← PoolManager.feesDeltaWord_zero_left, feesDeltaWord_high,
          feesDeltaWord_low]
        obtain ⟨hm1, h128⟩ := aboveMath hlt1 hlt2
        refine ⟨?_, nonneg_signextend128_of_toInt128 (getAmount1DeltaSigned_nonneg hdNeg hm1) h128⟩
        rw [show U256.signextend 0xf 0 = 0 from by decide]
        exact le_refl 0
  obtain ⟨upperFits, lowerFits, _, upperOK, lowerOK⟩ :=
    joinDeltaWord_sub_fees_facts highFits lowFits hPrincNonneg.1 hPrincNonneg.2
  have hStateV := modifyNegative_state_preserves V C childRec slot
    (positionLiquidityStoreWord old (positionLiquiditySum old d)) in0 in1 base lo up lower upper
    tick key (positionLiquidityStoreWord current new) key0 key1 high low
  have entered : V = Lp.callbackWorld W a o := childWorld
  have hVState : V.state = W.state :=
    (congrArg World.state entered).trans (Lp.callbackWorld_state W a o)
  have hKept := modifyNegative_othersKept V C childRec slot
    (positionLiquidityStoreWord old (positionLiquiditySum old d)) in0 in1 base lo up lower upper
    tick key (positionLiquidityStoreWord current new) key0 key1 high low
  exact ⟨a0, a1, owed, ticks, lowerAligned, upperAligned, positionFits, fits0, fits1,
    belowMath, insideMath, aboveMath, highFits, lowFits, keys, keyCount0, keyCount1,
    empty0, empty1, countEmpty, delta, fees, rfl, rfl, receipt.1, receipt.2, upperFits, lowerFits, upperOK,
    lowerOK, keys, keyCount0, keyCount1,
    fun b => (hStateV.1 b).trans (congrArg (fun s => (s.get b).code) hVState),
    hStateV.2.trans (congrArg (fun s => s.get Posm.addr) hVState),
    fun r hr => (hKept r hr).trans (congrArg (fun w => w.state.get r) entered), tailGoal⟩


/-- **The settlement of the removal, keeping the walk's lets, with the fees word named.** As
`Lp.callback_negativeModify_settleKeep`, and the returned `fees` word is the core's fee word: the
fees accrued since the position's checkpoints, `PoolManager.feesDeltaWord` of the two growth
differences inside the range times the position's liquidity (the lets of `Lp.NegativeModifyCore`,
restated at the modification child the tail is read at).  Within the gas the branch needs: for a child given at least `M`
gas, `M` covering the priced prefix's costliest `78567` and the branch's need
(`negativeModifyBudget`), the receipt's charge is at most `M`. -/
theorem Lp.callback_negativeModify_settleKeepFeesQuietAt
    {W : World} {a : Address} {t : U256} {x : Nat} {min0 min1 : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop} {M : Nat}
    (hx : 0 < x)
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.valsWith W a t x min0 min1)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    78567 ≤ M → M ≤ child.message.gas →
    negativeModifyBudget child.checkpoint.world child.message.context ≤ M →
    Lp.NegativeModifyCore W a t x min0 min1 site access tail →
    Lp.NegativeModifyCore W a t x min0 min1 site access fun child' after low finalCharge =>
      ∃ delta fees : U256, low = U256.signextend 0xf delta ∧
      (let C := child'.message.context
        let V := child'.checkpoint.world
        let d := U256.signextend 0xf (cw C 0xe4)
        let base := poolSlot C
        let lo := U256.signextend 2 (cw C 0xa4)
        let up := U256.signextend 2 (cw C 0xc4)
        let slot := PoolManager.positionSlot base C.caller lo up (cw C 0x104)
        let tickWorld := tickFlagsWorld V C
        let old := sget tickWorld C slot
        let liq := old.and PoolManager.mask128W
        let in0 := PoolManager.insideWord tickWorld C.recipient base lo up 1
        let in1 := PoolManager.insideWord tickWorld C.recipient base lo up 2
        let written := sstoreWorld tickWorld C.recipient slot
          (positionLiquidityStoreWord old (positionLiquiditySum old d))
        fees = PoolManager.feesDeltaWord
          (feeMulDivWord (in0 - sget written C (slot + 1)) liq)
          (feeMulDivWord (in1 - sget written C (slot + 2)) liq)) ∧
      let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
      let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
      let packed := U256.or (upperDiff <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff lowerDiff)
      let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
      let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
      PositionManager.GasCallback.NegativeModifyCallbackReceiptAt M site child' delta fees after finalCharge ∧
      ChildKeeps child' (CallView.CallsAre · []) ∧
      U256.signextend 0xf upperDiff = upperDiff ∧
      U256.signextend 0xf lowerDiff = lowerDiff ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 ∧
      takeKey0 ≠ takeKey1 ∧ takeKey0 ≠ PoolManager.countSlotU256 ∧
      takeKey1 ≠ PoolManager.countSlotU256 ∧
      (∀ b : Address, (after.state.get b).code = (W.state.get b).code) ∧
      after.state.get Posm.addr = W.state.get Posm.addr ∧
      tail child' after (U256.signextend 0xf delta) finalCharge := by
  intro child childCaller childRec childPacket childWorld spawned prefixGas enough budget core
  refine (Lp.callback_negativeModify_settleKeepFeesQuietKept (o := Posm.addr) hx hmgr quiet siteStatic sitePacket
    request.fork (quiet.caller_ne childCaller) childRec childPacket childWorld spawned prefixGas enough budget core).mono ?_
  rintro after low finalCharge ⟨delta, fees, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
    -, tl⟩
  exact ⟨delta, fees, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, tl⟩

/-- **The settlement of the removal, keeping the walk's lets, with the fees word named.** As
`Lp.callback_negativeModify_settleKeep`, and the returned `fees` word is the core's fee word: the
fees accrued since the position's checkpoints, `PoolManager.feesDeltaWord` of the two growth
differences inside the range times the position's liquidity (the lets of `Lp.NegativeModifyCore`,
restated at the modification child the tail is read at). -/
theorem Lp.callback_negativeModify_settleKeepFeesQuiet
    {W : World} {a : Address} {t : U256} {x : Nat} {min0 min1 : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop}
    (hx : 0 < x)
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.valsWith W a t x min0 min1)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    363165 ≤ child.message.gas →
    Lp.NegativeModifyCore W a t x min0 min1 site access tail →
    Lp.NegativeModifyCore W a t x min0 min1 site access fun child' after low finalCharge =>
      ∃ delta fees : U256, low = U256.signextend 0xf delta ∧
      (let C := child'.message.context
        let V := child'.checkpoint.world
        let d := U256.signextend 0xf (cw C 0xe4)
        let base := poolSlot C
        let lo := U256.signextend 2 (cw C 0xa4)
        let up := U256.signextend 2 (cw C 0xc4)
        let slot := PoolManager.positionSlot base C.caller lo up (cw C 0x104)
        let tickWorld := tickFlagsWorld V C
        let old := sget tickWorld C slot
        let liq := old.and PoolManager.mask128W
        let in0 := PoolManager.insideWord tickWorld C.recipient base lo up 1
        let in1 := PoolManager.insideWord tickWorld C.recipient base lo up 2
        let written := sstoreWorld tickWorld C.recipient slot
          (positionLiquidityStoreWord old (positionLiquiditySum old d))
        fees = PoolManager.feesDeltaWord
          (feeMulDivWord (in0 - sget written C (slot + 1)) liq)
          (feeMulDivWord (in1 - sget written C (slot + 2)) liq)) ∧
      let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
      let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
      let packed := U256.or (upperDiff <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff lowerDiff)
      let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
      let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
      PositionManager.GasCallback.NegativeModifyCallbackReceipt site child' delta fees after finalCharge ∧
      ChildKeeps child' (CallView.CallsAre · []) ∧
      U256.signextend 0xf upperDiff = upperDiff ∧
      U256.signextend 0xf lowerDiff = lowerDiff ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 ∧
      takeKey0 ≠ takeKey1 ∧ takeKey0 ≠ PoolManager.countSlotU256 ∧
      takeKey1 ≠ PoolManager.countSlotU256 ∧
      (∀ b : Address, (after.state.get b).code = (W.state.get b).code) ∧
      after.state.get Posm.addr = W.state.get Posm.addr ∧
      tail child' after (U256.signextend 0xf delta) finalCharge := by
  intro child childCaller childRec childPacket childWorld spawned enough core
  exact Lp.callback_negativeModify_settleKeepFeesQuietAt hx hmgr quiet siteStatic sitePacket request
    childCaller childRec childPacket childWorld spawned (by decide) enough
    (negativeModifyBudget_le _ _) core

/-- As `Lp.callback_negativeModify_settleKeepFees`, within the gas the branch needs, `M`. -/
theorem Lp.callback_negativeModify_settleKeepFeesAt
    {W : World} {a : Address} {t : U256} {x : Nat} {min0 min1 : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop} {M : Nat}
    (hx : 0 < x)
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.valsWith W a t x min0 min1)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    78567 ≤ M → M ≤ child.message.gas →
    negativeModifyBudget child.checkpoint.world child.message.context ≤ M →
    Lp.NegativeModifyCore W a t x min0 min1 site access tail →
    Lp.NegativeModifyCore W a t x min0 min1 site access fun child' after low finalCharge =>
      ∃ delta fees : U256, low = U256.signextend 0xf delta ∧
      (let C := child'.message.context
        let V := child'.checkpoint.world
        let d := U256.signextend 0xf (cw C 0xe4)
        let base := poolSlot C
        let lo := U256.signextend 2 (cw C 0xa4)
        let up := U256.signextend 2 (cw C 0xc4)
        let slot := PoolManager.positionSlot base C.caller lo up (cw C 0x104)
        let tickWorld := tickFlagsWorld V C
        let old := sget tickWorld C slot
        let liq := old.and PoolManager.mask128W
        let in0 := PoolManager.insideWord tickWorld C.recipient base lo up 1
        let in1 := PoolManager.insideWord tickWorld C.recipient base lo up 2
        let written := sstoreWorld tickWorld C.recipient slot
          (positionLiquidityStoreWord old (positionLiquiditySum old d))
        fees = PoolManager.feesDeltaWord
          (feeMulDivWord (in0 - sget written C (slot + 1)) liq)
          (feeMulDivWord (in1 - sget written C (slot + 2)) liq)) ∧
      let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
      let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
      let packed := U256.or (upperDiff <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff lowerDiff)
      let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
      let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
      PositionManager.GasCallback.NegativeModifyCallbackReceiptAt M site child' delta fees after finalCharge ∧
      U256.signextend 0xf upperDiff = upperDiff ∧
      U256.signextend 0xf lowerDiff = lowerDiff ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 ∧
      takeKey0 ≠ takeKey1 ∧ takeKey0 ≠ PoolManager.countSlotU256 ∧
      takeKey1 ≠ PoolManager.countSlotU256 ∧
      (∀ b : Address, (after.state.get b).code = (W.state.get b).code) ∧
      after.state.get Posm.addr = W.state.get Posm.addr ∧
      tail child' after (U256.signextend 0xf delta) finalCharge := by
  intro child childCaller childRec childPacket childWorld spawned prefixGas enough budget core
  obtain ⟨a0, a1, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14,
      p15, p16, p17, delta, fees, low, accrued, receipt, _, rest⟩ :=
    Lp.callback_negativeModify_settleKeepFeesQuietAt hx hmgr quiet siteStatic sitePacket request
      childCaller childRec childPacket childWorld spawned prefixGas enough budget core
  exact ⟨a0, a1, p0, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14,
    p15, p16, p17, delta, fees, low, accrued, receipt, rest⟩

/-- Retain the accrued fees and accounting facts of the settled removal. -/
theorem Lp.callback_negativeModify_settleKeepFees
    {W : World} {a : Address} {t : U256} {x : Nat} {min0 min1 : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop}
    (hx : 0 < x)
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.valsWith W a t x min0 min1)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    363165 ≤ child.message.gas →
    Lp.NegativeModifyCore W a t x min0 min1 site access tail →
    Lp.NegativeModifyCore W a t x min0 min1 site access fun child' after low finalCharge =>
      ∃ delta fees : U256, low = U256.signextend 0xf delta ∧
      (let C := child'.message.context
        let V := child'.checkpoint.world
        let d := U256.signextend 0xf (cw C 0xe4)
        let base := poolSlot C
        let lo := U256.signextend 2 (cw C 0xa4)
        let up := U256.signextend 2 (cw C 0xc4)
        let slot := PoolManager.positionSlot base C.caller lo up (cw C 0x104)
        let tickWorld := tickFlagsWorld V C
        let old := sget tickWorld C slot
        let liq := old.and PoolManager.mask128W
        let in0 := PoolManager.insideWord tickWorld C.recipient base lo up 1
        let in1 := PoolManager.insideWord tickWorld C.recipient base lo up 2
        let written := sstoreWorld tickWorld C.recipient slot
          (positionLiquidityStoreWord old (positionLiquiditySum old d))
        fees = PoolManager.feesDeltaWord
          (feeMulDivWord (in0 - sget written C (slot + 1)) liq)
          (feeMulDivWord (in1 - sget written C (slot + 2)) liq)) ∧
      let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
      let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
      let packed := U256.or (upperDiff <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff lowerDiff)
      let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
      let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
      PositionManager.GasCallback.NegativeModifyCallbackReceipt site child' delta fees after finalCharge ∧
      U256.signextend 0xf upperDiff = upperDiff ∧
      U256.signextend 0xf lowerDiff = lowerDiff ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 ∧
      takeKey0 ≠ takeKey1 ∧ takeKey0 ≠ PoolManager.countSlotU256 ∧
      takeKey1 ≠ PoolManager.countSlotU256 ∧
      (∀ b : Address, (after.state.get b).code = (W.state.get b).code) ∧
      after.state.get Posm.addr = W.state.get Posm.addr ∧
      tail child' after (U256.signextend 0xf delta) finalCharge := by
  intro child childCaller childRec childPacket childWorld spawned enough core
  exact Lp.callback_negativeModify_settleKeepFeesAt hx hmgr quiet siteStatic sitePacket request
    childCaller childRec childPacket childWorld spawned (by decide) enough
    (negativeModifyBudget_le _ _) core

/-- As `Lp.callback_negativeModify_settleKeep`, within the gas the branch needs, `M`. -/
theorem Lp.callback_negativeModify_settleKeepAt
    {W : World} {a : Address} {t : U256} {x : Nat} {min0 min1 : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop} {M : Nat}
    (hx : 0 < x)
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.valsWith W a t x min0 min1)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    78567 ≤ M → M ≤ child.message.gas →
    negativeModifyBudget child.checkpoint.world child.message.context ≤ M →
    Lp.NegativeModifyCore W a t x min0 min1 site access tail →
    Lp.NegativeModifyCore W a t x min0 min1 site access fun child' after low finalCharge =>
      ∃ delta fees : U256, low = U256.signextend 0xf delta ∧
      let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
      let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
      let packed := U256.or (upperDiff <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff lowerDiff)
      let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
      let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
      PositionManager.GasCallback.NegativeModifyCallbackReceiptAt M site child' delta fees after finalCharge ∧
      U256.signextend 0xf upperDiff = upperDiff ∧
      U256.signextend 0xf lowerDiff = lowerDiff ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 ∧
      takeKey0 ≠ takeKey1 ∧ takeKey0 ≠ PoolManager.countSlotU256 ∧
      takeKey1 ≠ PoolManager.countSlotU256 ∧
      (∀ b : Address, (after.state.get b).code = (W.state.get b).code) ∧
      after.state.get Posm.addr = W.state.get Posm.addr ∧
      tail child' after (U256.signextend 0xf delta) finalCharge := by
  intro child childCaller childRec childPacket childWorld spawned prefixGas enough budget core
  obtain ⟨a0, a1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    delta, fees, hlow, _, rest⟩ :=
    Lp.callback_negativeModify_settleKeepFeesAt hx hmgr quiet siteStatic sitePacket request
      childCaller childRec childPacket childWorld spawned prefixGas enough budget core
  exact ⟨a0, a1, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    delta, fees, hlow, rest⟩

/-- **The settlement of the removal, keeping the walk's lets.** As
`Lp.callback_negativeModify_settleCore`, but the conclusion stays inside `Lp.NegativeModifyCore`:
for the same amounts `a0`, `a1`, the modification child's settled world is the world `w2` its lets
compute, and its credit word is that `low`. The settled facts are those of the old helper. -/
theorem Lp.callback_negativeModify_settleKeep
    {W : World} {a : Address} {t : U256} {x : Nat} {min0 min1 : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop}
    (hx : 0 < x)
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.valsWith W a t x min0 min1)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    363165 ≤ child.message.gas →
    Lp.NegativeModifyCore W a t x min0 min1 site access tail →
    Lp.NegativeModifyCore W a t x min0 min1 site access fun child' after low finalCharge =>
      ∃ delta fees : U256, low = U256.signextend 0xf delta ∧
      let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
      let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
      let packed := U256.or (upperDiff <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff lowerDiff)
      let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
      let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
      PositionManager.GasCallback.NegativeModifyCallbackReceipt site child' delta fees after finalCharge ∧
      U256.signextend 0xf upperDiff = upperDiff ∧
      U256.signextend 0xf lowerDiff = lowerDiff ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 ∧
      takeKey0 ≠ takeKey1 ∧ takeKey0 ≠ PoolManager.countSlotU256 ∧
      takeKey1 ≠ PoolManager.countSlotU256 ∧
      (∀ b : Address, (after.state.get b).code = (W.state.get b).code) ∧
      after.state.get Posm.addr = W.state.get Posm.addr ∧
      tail child' after (U256.signextend 0xf delta) finalCharge := by
  intro child childCaller childRec childPacket childWorld spawned enough core
  exact Lp.callback_negativeModify_settleKeepAt hx hmgr quiet siteStatic sitePacket request
    childCaller childRec childPacket childWorld spawned (by decide) enough
    (negativeModifyBudget_le _ _) core

/-- Shared settlement helper for both unnotified and notified negative-liquidity withdrawals. -/
private theorem Lp.callback_negativeModify_settleCore
    {W : World} {a : Address} {t : U256} {x : Nat} {min0 min1 : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop} {M : Nat}
    (hx : 0 < x)
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.valsWith W a t x min0 min1)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    78567 ≤ M → M ≤ child.message.gas →
    negativeModifyBudget child.checkpoint.world child.message.context ≤ M →
    Lp.NegativeModifyCore W a t x min0 min1 site access tail →
    ∃ (delta fees : U256) (after : World) (finalCharge : Nat),
      let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
      let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
      let packed := U256.or (upperDiff <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff lowerDiff)
      let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
      let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
      PositionManager.GasCallback.NegativeModifyCallbackReceiptAt M site child delta fees after finalCharge ∧
      U256.signextend 0xf upperDiff = upperDiff ∧
      U256.signextend 0xf lowerDiff = lowerDiff ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 ∧
      takeKey0 ≠ takeKey1 ∧ takeKey0 ≠ PoolManager.countSlotU256 ∧
      takeKey1 ≠ PoolManager.countSlotU256 ∧
      (∀ b : Address, (after.state.get b).code = (W.state.get b).code) ∧
      after.state.get Posm.addr = W.state.get Posm.addr ∧
      tail child after (U256.signextend 0xf delta) finalCharge := by
  intro child childCaller childRec childPacket childWorld spawned prefixGas enough budget core
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, delta, fees, _, rest⟩ :=
    Lp.callback_negativeModify_settleKeepAt hx hmgr quiet siteStatic sitePacket request
      childCaller childRec childPacket childWorld spawned prefixGas enough budget core
  exact ⟨delta, fees, _, _, rest⟩

private theorem Lp.callback_negativeModify_settleCoreQuiet
    {W : World} {a : Address} {t : U256} {x : Nat} {min0 min1 : Nat} {recipient : Address}
    {site : Frame.Running} {access : Nat}
    {tail : Frame → World → U256 → Nat → Prop} {M : Nat}
    (hx : 0 < x)
    (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.valsWith W a t x min0 min1)) :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    78567 ≤ M → M ≤ child.message.gas →
    negativeModifyBudget child.checkpoint.world child.message.context ≤ M →
    Lp.NegativeModifyCore W a t x min0 min1 site access tail →
    ∃ (delta fees : U256) (after : World) (finalCharge : Nat),
      let upperDiff := delta.arithmeticShiftRight 128 - fees.arithmeticShiftRight 128
      let lowerDiff := U256.signextend 0xf delta - U256.signextend 0xf fees
      let packed := U256.or (upperDiff <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff lowerDiff)
      let takeKey0 := currencyDeltaKey site.context (cw site.context 0x224)
      let takeKey1 := currencyDeltaKey site.context (cw site.context 0x244)
      PositionManager.GasCallback.NegativeModifyCallbackReceiptAt M site child delta fees after finalCharge ∧
      ChildKeeps child (CallView.CallsAre · []) ∧
      U256.signextend 0xf upperDiff = upperDiff ∧
      U256.signextend 0xf lowerDiff = lowerDiff ∧
      U256.sltCheck (U256.signextend 0xf (packed.arithmeticShiftRight 128)) 0 = 0 ∧
      U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf packed)) 0 = 0 ∧
      takeKey0 ≠ takeKey1 ∧ takeKey0 ≠ PoolManager.countSlotU256 ∧
      takeKey1 ≠ PoolManager.countSlotU256 ∧
      (∀ b : Address, (after.state.get b).code = (W.state.get b).code) ∧
      after.state.get Posm.addr = W.state.get Posm.addr ∧
      tail child after (U256.signextend 0xf delta) finalCharge := by
  intro child childCaller childRec childPacket childWorld spawned prefixGas enough budget core
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, delta, fees, _, _, rest⟩ :=
    Lp.callback_negativeModify_settleKeepFeesQuietAt hx hmgr quiet siteStatic sitePacket request
      childCaller childRec childPacket childWorld spawned prefixGas enough budget core
  exact ⟨delta, fees, _, _, rest⟩

/-- **The removal returns in the world the walk computes** (for the withdrawal run's after-world).
At the removal `CALL` of a withdrawal's callback frame (`site`, with the premises
`Lp.withdrawalUntil_negative_finishesCounted` has there: the callback's request, its call data, not
static, the child's caller, recipient, call data and checkpoint world, the gas floor
`Lp.withdrawGasFloorAt` at a need within `M` (`Lp.ModifyWithin`) and the grants of the two outer calls), and the accounting conditions
`Lp.NegativeModifyCore` with any tail: for the same amounts `a0`, `a1`, any run of the entered
modification child ends, once settled, in a success whose output is the two words `delta`, `fees`,
whose world is the world `w2` the core's lets compute, and whose credit word `low` is `delta`'s
low half. -/
theorem Lp.negativeModify_returns {W : World} {a : Address} {t : U256} {x : Nat} {min0 min1 : Nat}
    {recipient : Address} {site : Frame.Running} {access G g g0 g1 : Nat}
    {tail : Frame → World → U256 → Nat → Prop}
    (hx : 0 < x) (hmgr : W.state.getCode manager = managerCode)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    {M : Nat} (within : Lp.ModifyWithin W a t x M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (callbackFloor : except64th (except64th (G - 4258) - 1190) ≤ g)
    (siteStatic : site.context.isStatic = false)
    (sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient)
    (request : PositionManager.GasCallback.Req site.context (Lp.valsWith W a t x min0 min1))
    {cr : Frame.Running} {raw : Except Fault Frame.Exit} :
    let child := modifyChild site.context (Lp.callbackWorld W a) site.state
      (Lp.valsWith W a t x min0 min1) site.state.machine.gasLeft access
    except64th (g - 21471) ≤ child.message.gas →
    child.message.context.caller = Posm.addr →
    child.message.context.recipient = manager →
    child.message.context.calldata = Lp.modifyCalldata W t x →
    child.checkpoint.world = Lp.callbackWorld W a →
    step site = .ok (.spawn child ⟨.call 0x240 64, false⟩ 0x5792) →
    Lp.NegativeModifyCore W a t x min0 min1 site access tail →
    enter child = .run cr → Frame.Run cr (.exit raw) →
    Lp.NegativeModifyCore W a t x min0 min1 site access fun child' after low _ =>
      ∃ delta fees : U256, low = U256.signextend 0xf delta ∧ ∃ gas meter sub trail,
        raw >>= settle child' = .ok (.success (delta.toBytes ++ fees.toBytes) gas meter after sub trail) := by
  intro child childFloor childCaller childRec childPacket childWorld spawned core entered run
  obtain ⟨_, _, modGrant⟩ := within.floor_bounds hgas
  have prefixM := within.1
  have enough : M ≤ child.message.gas :=
    (modGrant.trans (except64th_mono (Nat.sub_le_sub_right callbackFloor 21471))).trans childFloor
  refine (Lp.callback_negativeModify_settleKeepAt hx hmgr quiet siteStatic sitePacket request
    childCaller childRec childPacket childWorld spawned within.1 enough
    (within.budget childCaller childRec childPacket childWorld) core).mono ?_
  intro after low finalCharge ⟨delta, fees, hlow, receipt, _⟩
  obtain ⟨_, _, _, _, running, out, G', meter, sub, trail, entered', ⟨modRun⟩, settled, _⟩ :=
    receipt
  cases entered.symm.trans entered'
  cases Frame.Run.exit_unique run modRun
  exact ⟨delta, fees, hlow, G' - finalCharge, meter, sub, trail, settled⟩

/-- Finish an actual unnotified negative-liquidity withdrawal and relock both frames.
The scoped continuation supplies the accounting and transfer conditions at the
modification CALL selected by the execution prefix. -/
theorem Lp.withdrawalUntil_negative_finishesCountedKeeps {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (x : Nat) (recipient : Address)
    (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t x recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t x).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t x) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.NegativeModifyContinuation W ctx.caller t x site access g0 g1 d0 d1) :
    ∃ out, RunKeeps ⟨0, ctx, s⟩ (.ok (.finished [] out))
      (Lp.WithdrawalCalls W ctx t x 0 0 recipient) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world := by
  obtain ⟨outerMinimum, floorBound, modGrant⟩ := within.floor_bounds hgas
  have prefixM := within.1
  have floorBound' :
      21471 + M + (841 + (650 + PositionManager.GasCallback.takePairBodyGas g0 g1)) ≤
        except64th (except64th (G - 4258) - 1190) := by
    exact floorBound
  have callbackMinimum : 21471 ≤ except64th (except64th (G - 4258) - 1190) := by omega
  refine Lp.withdrawalUntil_finishesWithCallbackKeeps
    (Qc := Lp.WithdrawalCallbackCalls W ctx.caller t x 0 0 recipient) W t x recipient deadline hcode hfork hcd
    hlive hdl hstatic
    (by omega) hrec hlock hlocked hmgr hposm hfresh hwarm outerMinimum (by omega) ?_
  intro callback state rec code caller value static depth block packet saved callbackFloor
    callbackLe width fresh mgrWarm
  have cbFork : callback.message.context.block.fork ∈ managerForks := by rwa [block]
  have cbDepth : 2 + max d0 d1 ≤ callback.message.context.depthLeft := by omega
  have cbMin : 21471 ≤ callback.message.gas := callbackMinimum.trans callbackFloor
  obtain ⟨site, callbackWalk, atCall, context, siteLo, siteHi, child, pending, _, spawned,
      childFloor, _, _, childCaller, childRec, _, _, _, _, _, childPacket, childWorld, _, _, _, _,
      paid, access, accessBound, modeled, pendingEq⟩ :=
    Lp.callback_opens_modify (W := W) ctx.caller t x (Lp.currency W t 0) (Lp.currency W t 1) recipient
      code cbFork packet value (by omega) rec caller hside hpart hmgr fresh mgrWarm cbMin width
  have model : child = modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
      (Lp.valsWith W ctx.caller t x 0 0) site.state.machine.gasLeft access := by
    simpa only [context] using modeled
  rw [model, pendingEq] at spawned
  rw [model] at childFloor childCaller childRec childPacket childWorld
  have enough := (modGrant.trans
    (except64th_mono (Nat.sub_le_sub_right callbackFloor 21471))).trans childFloor
  have siteLo' : callback.message.gas - 21371 ≤ site.state.machine.gasLeft := siteLo
  have siteHi' : site.state.machine.gasLeft ≤ callback.message.gas := siteHi
  have siteHiG : site.state.machine.gasLeft ≤ G := siteHi'.trans callbackLe
  have request : PositionManager.GasCallback.Req site.context (Lp.valsWith W ctx.caller t x 0 0) := by
    rw [context]
    exact Lp.callback_req W ctx.caller t x _ _ recipient code cbFork packet value caller
  have siteDepth : 2 + max d0 d1 ≤ site.context.depthLeft :=
    Eq.mpr (congrArg (fun c : CallContext => 2 + max d0 d1 ≤ c.depthLeft) context) cbDepth
  have siteStatic : site.context.isStatic = false := by rwa [context]
  have sitePacket : site.context.calldata =
      Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient := by
    rwa [context]
  have core := accounting callback state site access rec code caller value static depth block packet
    saved callbackFloor callbackLe fresh (callbackWalk.map Subtype.val) atCall context siteLo' siteHiG accessBound spawned
  obtain ⟨delta, fees, after, finalCharge, receipt, noCalls, upperFits, lowerFits, upperOK, lowerOK,
      keys, keyCount0, keyCount1, _, _, tailData⟩ :=
    Lp.callback_negativeModify_settleCoreQuiet hx hmgr quiet siteStatic sitePacket request
      childCaller childRec childPacket childWorld spawned within.1 enough
      (within.budget childCaller childRec childPacket childWorld) core
  obtain ⟨_, obs0, obs1, obsCount, running, modOut, G', meter, sub, trail,
      entered, ⟨modRun⟩, settled, lowerGas, upperGas, chargeBound⟩ := receipt
  obtain ⟨stage0, skip0, transfer0, transfer1⟩ := tailData
  obtain ⟨childSumLo, childSumHi⟩ :=
    Lp.modifyChild_gasBounds (ctx := site.context) (before := Lp.callbackWorld W ctx.caller)
      (s := site.state) (v := Lp.valsWith W ctx.caller t x 0 0)
      accessBound siteLo' siteHi' callbackLe cbMin
  have resumedGas : 841 + 650 + PositionManager.GasCallback.takePairBodyGas g0 g1 ≤
      (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
        (Lp.valsWith W ctx.caller t x 0 0) site.state.machine.gasLeft access).checkpoint.gasLeft +
      (G' - finalCharge) := by
    omega
  have resumedWidth :
      (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
        (Lp.valsWith W ctx.caller t x 0 0) site.state.machine.gasLeft access).checkpoint.gasLeft +
      (G' - finalCharge) < 2 ^ 256 := by
    omega
  obtain ⟨out, middle, tail, countZero⟩ :=
    PositionManager.GasCallback.callback_negativeModify_finishCountZeroWithQueries .leaf
      (r := site) (v := Lp.valsWith W ctx.caller t x 0 0) (before := Lp.callbackWorld W ctx.caller)
      (after := after) (L := site.state.machine.gasLeft) (acc := access)
      (childGas := G' - finalCharge) (g0 := g0) (g1 := g1) (d0 := d0) (d1 := d1)
      (delta := delta) (fees := fees)
      (modifyRunning := running) (modifyOut := modOut) (meter := meter) (sub := sub) (trail := trail)
      request paid siteStatic siteDepth flag spawned entered modRun settled
      upperFits lowerFits rfl upperOK lowerOK (PositionManager.GasCallback.lanesMeet_zero _)
      resumedGas resumedWidth
      keys keyCount0 keyCount1 obs0 obs1 obsCount stage0 skip0 transfer0 transfer1
  obtain ⟨walk⟩ := callbackWalk
  refine ⟨out, RunKeeps.prefix walk (tail.mono ?_), by simpa only [managerWord_toAddress] using countZero⟩
  intro items calls
  exact Lp.WithdrawalCallbackCalls.of_settled site access after middle delta fees sitePacket
    ⟨running, modOut, _, meter, sub, trail, entered, ⟨modRun⟩, settled⟩ noCalls calls

/-- The successful request returns with both locks restored. -/
theorem Lp.withdrawalUntil_negative_finishesCounted {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (x : Nat) (recipient : Address)
    (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t x recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t x).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t x) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.NegativeModifyContinuation W ctx.caller t x site access g0 g1 d0 d1) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world := by
  obtain ⟨out, keeps, rest⟩ := Lp.withdrawalUntil_negative_finishesCountedKeeps t x recipient deadline
    hcode hfork hcd hlive hdl hstatic hdepth hrec hlock hlocked hmgr hposm hside hx hpart
    quiet flag hfresh hwarm hG within hgas accounting
  exact ⟨out, keeps.nonempty, rest⟩

/-- `Lp.withdrawalUntil_negative_finishesCounted` at the largest deadline, `2^256 − 1`. -/
theorem Lp.withdrawal_negative_finishesCounted {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (x : Nat) (recipient : Address) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawal W t x recipient) (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t x).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t x) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.NegativeModifyContinuation W ctx.caller t x site access g0 g1 d0 d1) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world :=
  Lp.withdrawalUntil_negative_finishesCounted t x recipient (2 ^ 256 - 1) hcode hfork
    (hcd.trans (Lp.withdrawal_eq_until _ _ _ _)) (Lp.live_maxDeadline ctx) (by decide) hstatic
    hdepth hrec hlock hlocked hmgr hposm hside hx hpart quiet flag hfresh hwarm hG within hgas accounting

/-- Finish an actual notified negative-liquidity withdrawal and relock both frames.
The scoped continuation supplies the accounting, subscriber call, and transfer conditions
at the modification CALL selected by the execution prefix. -/
theorem Lp.withdrawal_negative_notified_finishesCounted {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (x : Nat) (recipient : Address) {g0 g1 gs d0 d1 ds : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawal W t x recipient) (hstatic : ctx.isStatic = false)
    (hdepth : max (4 + max d0 d1) (3 + ds) ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t x).info ≠ 0)
    (subPresent : (W.state.getCode (Lp.subscriber W t)).size.toU256 ≠ 0)
    (subOrdinary : getDelegatedCodeAddress (W.state.getCode (Lp.subscriber W t)) = none)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    (hgas : Lp.withdrawGasFloor true g0 g1 gs ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t x) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.NegativeModifyNotifiedContinuation W ctx.caller t x site access g0 g1 gs d0 d1 ds) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world := by
  obtain ⟨outerMinimum, floorBound, modGrant⟩ := Lp.withdrawGasFloor_bounds hgas
  have floorBound' :
      387136 + (7962 + max (inv64 gs) (gs + 559 + (650 + PositionManager.GasCallback.takePairBodyGas g0 g1))) ≤
        except64th (except64th (G - 4258) - 1190) := by
    simpa only [↓reduceIte] using floorBound
  have callbackMinimum : 21471 ≤ except64th (except64th (G - 4258) - 1190) := by omega
  refine Lp.withdrawal_finishesWithCallbackBounded W t x recipient hcode hfork hcd hstatic
    (by omega) hrec hlock hlocked hmgr hposm hfresh hwarm outerMinimum (by omega) ?_
  intro callback state rec code caller value static depth block packet saved callbackFloor
    callbackLe width fresh mgrWarm
  have cbFork : callback.message.context.block.fork ∈ managerForks := by rwa [block]
  have cbDepth : max (2 + max d0 d1) (1 + ds) ≤ callback.message.context.depthLeft := by omega
  have cbMin : 21471 ≤ callback.message.gas := callbackMinimum.trans callbackFloor
  obtain ⟨site, callbackWalk, atCall, context, siteLo, siteHi, child, pending, _, spawned,
      childFloor, _, _, childCaller, childRec, _, _, _, _, _, childPacket, childWorld, _, _, _, _,
      paid, access, accessBound, modeled, pendingEq⟩ :=
    Lp.callback_opens_modify (W := W) ctx.caller t x (Lp.currency W t 0) (Lp.currency W t 1) recipient
      code cbFork packet value (by omega) rec caller hside hpart hmgr fresh mgrWarm cbMin width
  have model : child = modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
      (Lp.valsWith W ctx.caller t x 0 0) site.state.machine.gasLeft access := by
    simpa only [context] using modeled
  rw [model, pendingEq] at spawned
  rw [model] at childFloor childCaller childRec childPacket childWorld
  have enough := (modGrant.trans
    (except64th_mono (Nat.sub_le_sub_right callbackFloor 21471))).trans childFloor
  have siteLo' : callback.message.gas - 21371 ≤ site.state.machine.gasLeft := siteLo
  have siteHi' : site.state.machine.gasLeft ≤ callback.message.gas := siteHi
  have siteHiG : site.state.machine.gasLeft ≤ G := siteHi'.trans callbackLe
  have request : PositionManager.GasCallback.Req site.context (Lp.valsWith W ctx.caller t x 0 0) := by
    rw [context]
    exact Lp.callback_req W ctx.caller t x _ _ recipient code cbFork packet value caller
  have siteRec : site.context.recipient = Posm.addr := by rwa [context]
  have siteDepth : max (2 + max d0 d1) (1 + ds) ≤ site.context.depthLeft :=
    Eq.mpr (congrArg (fun c : CallContext => max (2 + max d0 d1) (1 + ds) ≤ c.depthLeft) context) cbDepth
  have siteStatic : site.context.isStatic = false := by rwa [context]
  have sitePacket : site.context.calldata =
      Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient := by
    rwa [context]
  have core := accounting callback state site access rec code caller value static depth block packet
    saved callbackFloor callbackLe fresh (callbackWalk.map Subtype.val) atCall context siteLo' siteHiG accessBound spawned
  obtain ⟨delta, fees, after, finalCharge, receipt, upperFits, lowerFits, upperOK, lowerOK,
      keys, keyCount0, keyCount1, codeSame, posmSame, subscriberSuccess⟩ :=
    Lp.callback_negativeModify_settleCore hx hmgr quiet siteStatic sitePacket request
      childCaller childRec childPacket childWorld spawned (by decide) enough
      (negativeModifyBudget_le _ _) core
  obtain ⟨_, obs0, obs1, obsCount, running, modOut, G', meter, sub, trail,
      entered, ⟨modRun⟩, settled, lowerGas, upperGas, chargeBound⟩ := receipt
  have subWordEq :
      (PositionManager.GasCallback.subscriberWord after site.context
        (Lp.valsWith W ctx.caller t x 0 0).t).toAddress = Lp.subscriber W t := by
    have hSame : PositionManager.GasCallback.subscriberWord after site.context t =
        PositionManager.GasCallback.subscriberWord W site.context t := by
      unfold PositionManager.GasCallback.subscriberWord
      rw [siteRec, posmSame]
    exact (congrArg U256.toAddress hSame).trans (Lp.subscriber_eq W site.context t siteRec)
  have present :
      (after.state.get (PositionManager.GasCallback.subscriberWord after site.context
        (Lp.valsWith W ctx.caller t x 0 0).t).toAddress).code.size.toU256 ≠ 0 := by
    rw [subWordEq, codeSame]
    exact subPresent
  have ordinary :
      getDelegatedCodeAddress (after.state.get (PositionManager.GasCallback.subscriberWord after
        site.context (Lp.valsWith W ctx.caller t x 0 0).t).toAddress).code = none := by
    rw [subWordEq, codeSame]
    exact subOrdinary
  obtain ⟨childSumLo, childSumHi⟩ :=
    Lp.modifyChild_gasBounds (ctx := site.context) (before := Lp.callbackWorld W ctx.caller)
      (s := site.state) (v := Lp.valsWith W ctx.caller t x 0 0)
      accessBound siteLo' siteHi' callbackLe cbMin
  have resumedGas :
      7962 + max (inv64 gs) (gs + 559 + 650 + PositionManager.GasCallback.takePairBodyGas g0 g1) ≤
      (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
        (Lp.valsWith W ctx.caller t x 0 0) site.state.machine.gasLeft access).checkpoint.gasLeft +
      (G' - finalCharge) := by
    omega
  have resumedWidth :
      (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
        (Lp.valsWith W ctx.caller t x 0 0) site.state.machine.gasLeft access).checkpoint.gasLeft +
      (G' - finalCharge) + 4500 < 2 ^ 256 := by
    omega
  obtain ⟨out, ⟨tail⟩, countZero⟩ :=
    PositionManager.GasCallback.callback_negativeModify_notifiedFinishCountZero
      (r := site) (v := Lp.valsWith W ctx.caller t x 0 0) (before := Lp.callbackWorld W ctx.caller)
      (after := after) (L := site.state.machine.gasLeft) (acc := access)
      (childGas := G' - finalCharge) (g0 := g0) (g1 := g1) (gs := gs)
      (d0 := d0) (d1 := d1) (ds := ds) (delta := delta) (fees := fees)
      (modifyRunning := running) (modifyOut := modOut) (meter := meter) (sub := sub) (trail := trail)
      request paid siteStatic siteDepth flag present ordinary
      upperFits lowerFits upperOK lowerOK (PositionManager.GasCallback.lanesMeet_zero _) spawned entered modRun settled
      resumedGas resumedWidth keys keyCount0 keyCount1 obs0 obs1 obsCount subscriberSuccess
  obtain ⟨walk⟩ := callbackWalk
  exact ⟨out, ⟨Frame.Run.append walk tail⟩, by simpa only [managerWord_toAddress] using countZero⟩

/-- Finish an actual notified zero-amount withdrawal and relock both frames.
The scoped continuation supplies the accounting, subscriber call, and transfer conditions
at the modification CALL selected by the execution prefix. -/
theorem Lp.withdrawal_zero_notified_finishesCounted {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (recipient : Address) {g0 g1 gs d0 d1 ds : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawal W t 0 recipient) (hstatic : ctx.isStatic = false)
    (hdepth : max (4 + max d0 d1) (3 + ds) ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t 0).info ≠ 0)
    (subPresent : (W.state.getCode (Lp.subscriber W t)).size.toU256 ≠ 0)
    (subOrdinary : getDelegatedCodeAddress (W.state.getCode (Lp.subscriber W t)) = none)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    (hgas : Lp.withdrawGasFloor true g0 g1 gs ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.ZeroModifyNotifiedContinuation W ctx.caller t site access g0 g1 gs d0 d1 ds) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world := by
  obtain ⟨outerMinimum, floorBound, modGrant⟩ := Lp.withdrawGasFloor_bounds hgas
  have floorBound' :
      387136 + (7962 + max (inv64 gs) (gs + 559 + (650 + PositionManager.GasCallback.takePairBodyGas g0 g1))) ≤
        except64th (except64th (G - 4258) - 1190) := by
    simpa only [↓reduceIte] using floorBound
  have callbackMinimum : 21471 ≤ except64th (except64th (G - 4258) - 1190) := by omega
  refine Lp.withdrawal_finishesWithCallbackBounded W t 0 recipient hcode hfork hcd hstatic
    (by omega) hrec hlock hlocked hmgr hposm hfresh hwarm outerMinimum (by omega) ?_
  intro callback state rec code caller value static depth block packet saved callbackFloor
    callbackLe width fresh mgrWarm
  have cbFork : callback.message.context.block.fork ∈ managerForks := by rwa [block]
  have cbDepth : max (2 + max d0 d1) (1 + ds) ≤ callback.message.context.depthLeft := by omega
  have cbMin : 21471 ≤ callback.message.gas := callbackMinimum.trans callbackFloor
  obtain ⟨site, callbackWalk, atCall, context, siteLo, siteHi, child, pending, _, spawned,
      childFloor, _, _, childCaller, childRec, _, _, _, _, _, childPacket, childWorld, _, _, _, _,
      paid, access, accessBound, modeled, pendingEq⟩ :=
    Lp.callback_opens_modify (W := W) ctx.caller t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient
      code cbFork packet value (by omega) rec caller hside (Nat.zero_le _) hmgr fresh mgrWarm cbMin width
  have model : child = modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
      (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access := by
    simpa only [context] using modeled
  rw [model, pendingEq] at spawned
  rw [model] at childFloor childCaller childRec childPacket childWorld
  have enough : 75573 ≤
      (modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
        (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access).message.gas := by
    have hmod := (modGrant.trans (except64th_mono (Nat.sub_le_sub_right callbackFloor 21471))).trans childFloor
    omega
  have siteLo' : callback.message.gas - 21371 ≤ site.state.machine.gasLeft := siteLo
  have siteHi' : site.state.machine.gasLeft ≤ callback.message.gas := siteHi
  have siteHiG : site.state.machine.gasLeft ≤ G := siteHi'.trans callbackLe
  have request : PositionManager.GasCallback.Req site.context (Lp.vals W ctx.caller t 0) := by
    rw [context]
    exact Lp.callback_req W ctx.caller t 0 _ _ recipient code cbFork packet value caller
  have siteRec : site.context.recipient = Posm.addr := by rwa [context]
  have siteDepth : max (2 + max d0 d1) (1 + ds) ≤ site.context.depthLeft :=
    Eq.mpr (congrArg (fun c : CallContext => max (2 + max d0 d1) (1 + ds) ≤ c.depthLeft) context) cbDepth
  have siteStatic : site.context.isStatic = false := by rwa [context]
  have sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient := by
    rwa [context]
  have installed : ((Lp.callbackWorld W ctx.caller).state.get managerWord.toAddress).code =
      PoolManager.code := by
    rw [Lp.callbackWorld_state, managerWord_toAddress, PoolManager.code_eq_managerCode]
    exact hmgr
  have inputs := accounting callback state site access rec code caller value static depth block
    packet saved callbackFloor callbackLe fresh (callbackWalk.map Subtype.val) atCall context siteLo' siteHiG
    accessBound spawned
  unfold Lp.ZeroModifyNotifiedContinuation at inputs
  let child := modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
    (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access
  let C := child.message.context
  let V := child.checkpoint.world
  let base := poolSlot C
  let lo := U256.signextend 2 (cw C 0xa4)
  let hi := U256.signextend 2 (cw C 0xc4)
  let slot := PoolManager.positionSlot base C.caller lo hi (cw C 0x104)
  let liq := (sget V C slot).and PoolManager.mask128W
  let growth0 := PoolManager.insideWord V C.recipient base lo hi 1
  let growth1 := PoolManager.insideWord V C.recipient base lo hi 2
  let fees := PoolManager.feesDeltaWord
    (feeMulDivWord (growth0 - sget V C (slot + 1)) liq)
    (feeMulDivWord (growth1 - sget V C (slot + 2)) liq)
  let delta := PoolManager.feesDeltaWord (fees.arithmeticShiftRight 128) (U256.signextend 0xf fees)
  let high := delta.arithmeticShiftRight 128
  let low := U256.signextend 0xf delta
  let m := freshZeroPositionMemory C
  let events := modifyEventMemory m
  let postKey0 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0)
  let postKey1 := PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0)
  let checkpoints := positionCheckpointWorld V C.recipient slot growth0 growth1
  let first := accountDeltaWorld checkpoints C postKey0 high
  let final := accountDeltaWorld first C postKey1 low
  let charge := freshZeroPositionCharge V C + 52168
    + accountDeltaGas (tget checkpoints C postKey0) high
    + accountDeltaGas (tget first C postKey1) low
  let currency0 := cw site.context 0x224
  let currency1 := cw site.context 0x244
  let key0 := currencyDeltaKey site.context currency0
  let key1 := currencyDeltaKey site.context currency1
  obtain ⟨owed, live, fits0, fits1, keys, keyCount0, keyCount1, empty0, empty1, countEmpty,
      subscriberSuccess⟩ := inputs
  have modReq : Req C :=
    PositionManager.GasCallback.modifyChild_req (ctx := site.context)
      (W := Lp.callbackWorld W ctx.caller) (s := site.state) (v := Lp.vals W ctx.caller t 0)
      (L := site.state.machine.gasLeft) (acc := access) request.fork installed siteStatic
  have zeroDelta : U256.signextend 0xf (cw C 0xe4) = 0 := by
    have arg : cw C 0xe4 = 0 - (Lp.vals W ctx.caller t 0).x :=
      PositionManager.GasCallback.modifyChild_deltaWord (ctx := site.context)
        (W := Lp.callbackWorld W ctx.caller) (s := site.state) (v := Lp.vals W ctx.caller t 0)
        (L := site.state.machine.gasLeft) (acc := access)
    simpa only [arg, show (Lp.vals W ctx.caller t 0).x = 0 from rfl, U256.sub_self] using
      (show U256.signextend 0xf 0 = 0 by decide)
  have facts : Facts V C := by
    change V = Lp.callbackWorld W ctx.caller at childWorld
    rw [childWorld]
    exact Lp.modify_facts W ctx.caller t 0 childPacket (quiet.caller_ne childCaller) childRec quiet owed
  have hookWord : cw C 0x84 = (Lp.poolKey W t).hooks.toU256 :=
    Lp.modify_cw W t 0 childPacket 0x84 4 _ (by decide +kernel) rfl
  have disabled : ((cw C 0x84).and PoolManager.mask160W).and 0x100 = 0 := by
    rw [hookWord, show PoolManager.mask160W = addrMask by decide +kernel, and_mask160_addr]
    exact zeroCallback_afterHookDisabled _ quiet.2
  have callbackWord0 : currency0 = (Lp.poolKey W t).currency0.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x224) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x224 17 _ (by decide +kernel) rfl
  have callbackWord1 : currency1 = (Lp.poolKey W t).currency1.toU256 := by
    change Bytes.toU256 (site.context.calldata.sliceD (U256.toNat 0x244) 32 0) = _
    rw [sitePacket]
    exact Lp.callback_word t 0 _ _ recipient 0x244 18 _ (by decide +kernel) rfl
  have modWord0 : cw C 0x4 = currency0.and addrMask := by
    rw [callbackWord0, and_mask160_addr]
    exact Lp.modify_cw W t 0 childPacket 0x4 0 _ (by decide +kernel) rfl
  have modWord1 : cw C 0x24 = currency1.and addrMask := by
    rw [callbackWord1, and_mask160_addr]
    exact Lp.modify_cw W t 0 childPacket 0x24 1 _ (by decide +kernel) rfl
  have payer : C.caller = site.context.recipient := rfl
  obtain ⟨_, _, _, _, _, currencyMem0, currencyMem1⟩ := positionFeeMemory_facts V C false
  have event0 : events.wordAt 0xa0 = currency0.and addrMask :=
    (modifyEventMemory_wordAt m 0xa0 (by decide)).trans (currencyMem0.trans modWord0)
  have event1 : events.wordAt 0xc0 = currency1.and addrMask :=
    (modifyEventMemory_wordAt m 0xc0 (by decide)).trans (currencyMem1.trans modWord1)
  have mapped0 : postKey0 = key0 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xa0) = _
    rw [payer, event0]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency0
  have mapped1 : postKey1 = key1 := by
    change PoolManager.deltaSlotU256 C.caller.toU256 (events.wordAt 0xc0) = _
    rw [payer, event1]
    exact PositionManager.GasCallback.takePair_debitSlot site.context currency1
  have old0 : tget checkpoints C postKey0 = 0 := by
    rw [mapped0]
    exact empty0
  have checkpoint1 : tget checkpoints C postKey1 = 0 := by
    rw [mapped1]
    exact empty1
  have old1 : tget first C postKey1 = 0 := by
    have unchanged := (equalFees_postedWords (key0 := postKey0) (key1 := postKey1)
      (high := high) (low := 0) checkpoints C
      (fun eq => keys (mapped0.symm.trans (eq.trans mapped1)))
      (fun eq => keyCount0 (mapped0.symm.trans eq)) (fun eq => keyCount1 (mapped1.symm.trans eq))
      old0 checkpoint1 countEmpty).2.1
    change tget (accountDeltaWorld first C postKey1 0) C postKey1 = 0 at unchanged
    have zeroPosting : accountDeltaWorld first C postKey1 0 = first := by
      unfold accountDeltaWorld
      exact ite_eq_left (show (0 : U256) = 0 from rfl)
    exact Eq.mp (congrArg (fun w : World => tget w C postKey1 = 0) zeroPosting) unchanged
  have notPrecompile : ¬ C.block.rules.isPrecompile managerWord.toAddress :=
    request.fork.not_precompile (by decide +kernel)
  obtain ⟨_, running, modOut, G', meter, sub, trail, entered, ⟨modRun⟩, _, lowerGas, upperGas, _,
      chargeBound, settled⟩ :=
    modifyZero_successfulCall (f := child) (a := managerWord.toAddress)
      rfl rfl notPrecompile modReq facts zeroDelta disabled enough live fits0 fits1
      (fun _ => zeroCallback_signedGuard old0 high) (fun _ => zeroCallback_signedGuard old1 low)
  obtain ⟨obs0, obs1, obsCount⟩ :=
    equalFees_postedWords (key0 := postKey0) (key1 := postKey1) (high := high) (low := low)
      checkpoints C
      (fun eq => keys (mapped0.symm.trans (eq.trans mapped1)))
      (fun eq => keyCount0 (mapped0.symm.trans eq))
      (fun eq => keyCount1 (mapped1.symm.trans eq))
      old0 checkpoint1 countEmpty
  have obs0' : tget final C key0 = high :=
    (congrArg (tget final C) mapped0.symm).trans obs0
  have obs1' : tget final C key1 = low :=
    (congrArg (tget final C) mapped1.symm).trans obs1
  have hStateCp := positionCheckpointWorld_state_preserves V slot growth0 growth1
  rw [← childRec] at hStateCp
  have hFinalState : final.state = checkpoints.state :=
    (accountDeltaWorld_state first C postKey1 low).trans
      (accountDeltaWorld_state checkpoints C postKey0 high)
  have hVState : V.state = W.state := by
    change V = Lp.callbackWorld W ctx.caller at childWorld
    rw [childWorld, Lp.callbackWorld_state]
  have codeSame : ∀ b : Address, (final.state.get b).code = (W.state.get b).code := fun b => by
    rw [hFinalState]
    exact (hStateCp.1 b).trans (by rw [hVState])
  have posmSame : final.state.get Posm.addr = W.state.get Posm.addr := by
    rw [hFinalState]
    exact hStateCp.2.trans (by rw [hVState])
  have subWordEq :
      (PositionManager.GasCallback.subscriberWord final site.context
        (Lp.vals W ctx.caller t 0).t).toAddress = Lp.subscriber W t := by
    have hSame : PositionManager.GasCallback.subscriberWord final site.context t =
        PositionManager.GasCallback.subscriberWord W site.context t := by
      unfold PositionManager.GasCallback.subscriberWord
      rw [siteRec, posmSame]
    exact (congrArg U256.toAddress hSame).trans (Lp.subscriber_eq W site.context t siteRec)
  have present :
      (final.state.get (PositionManager.GasCallback.subscriberWord final site.context
        (Lp.vals W ctx.caller t 0).t).toAddress).code.size.toU256 ≠ 0 := by
    rw [subWordEq, codeSame]
    exact subPresent
  have ordinary :
      getDelegatedCodeAddress (final.state.get (PositionManager.GasCallback.subscriberWord final
        site.context (Lp.vals W ctx.caller t 0).t).toAddress).code = none := by
    rw [subWordEq, codeSame]
    exact subOrdinary
  have hDeltaEq : delta = fees := feesDeltaWord_roundtrip fees
  have hUpperZero : high - fees.arithmeticShiftRight 128 = 0 := by
    dsimp only [high]
    rw [hDeltaEq]
    exact sub_self_word _
  have hLowerZero : low - U256.signextend 0xf fees = 0 := by
    dsimp only [low]
    rw [hDeltaEq]
    exact sub_self_word _
  have upperFits : U256.signextend 0xf (high - fees.arithmeticShiftRight 128) =
      high - fees.arithmeticShiftRight 128 := by
    rw [hUpperZero]; decide
  have lowerFits : U256.signextend 0xf (low - U256.signextend 0xf fees) =
      low - U256.signextend 0xf fees := by
    rw [hLowerZero]; decide
  have upperOK : U256.sltCheck (U256.signextend 0xf
      ((U256.or ((high - fees.arithmeticShiftRight 128) <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff (low - U256.signextend 0xf fees))).arithmeticShiftRight 128)) 0 = 0 := by
    rw [hUpperZero, hLowerZero]; decide
  have lowerOK : U256.sltCheck (U256.signextend 0xf (U256.signextend 0xf
      (U256.or ((high - fees.arithmeticShiftRight 128) <<< (128 : Nat))
        (U256.and 0xffffffffffffffffffffffffffffffff (low - U256.signextend 0xf fees))))) 0 = 0 := by
    rw [hUpperZero, hLowerZero]; decide
  obtain ⟨childSumLo, childSumHi⟩ :=
    Lp.modifyChild_gasBounds (ctx := site.context) (before := Lp.callbackWorld W ctx.caller)
      (s := site.state) (v := Lp.vals W ctx.caller t 0)
      accessBound siteLo' siteHi' callbackLe cbMin
  have resumedGas :
      7962 + max (inv64 gs) (gs + 559 + 650 + PositionManager.GasCallback.takePairBodyGas g0 g1) ≤
      child.checkpoint.gasLeft + (G' - charge) := by
    change _ ≤ child.checkpoint.gasLeft + child.message.gas at childSumLo
    change child.message.gas ≤ G' at lowerGas
    change charge ≤ 75573 at chargeBound
    omega
  have resumedWidth : child.checkpoint.gasLeft + (G' - charge) + 4500 < 2 ^ 256 := by
    change child.checkpoint.gasLeft + child.message.gas ≤ _ at childSumHi
    change G' ≤ child.message.gas + 66200 at upperGas
    omega
  obtain ⟨out, ⟨tail⟩, countZero⟩ :=
    PositionManager.GasCallback.callback_negativeModify_notifiedFinishCountZero
      (r := site) (v := Lp.vals W ctx.caller t 0) (before := Lp.callbackWorld W ctx.caller)
      (after := final) (L := site.state.machine.gasLeft) (acc := access)
      (childGas := G' - charge) (g0 := g0) (g1 := g1) (gs := gs)
      (d0 := d0) (d1 := d1) (ds := ds) (delta := delta) (fees := fees)
      (modifyRunning := running) (modifyOut := modOut) (meter := meter) (sub := sub) (trail := trail)
      request paid siteStatic siteDepth flag present ordinary
      upperFits lowerFits upperOK lowerOK (PositionManager.GasCallback.lanesMeet_zero _) spawned entered modRun settled
      resumedGas resumedWidth keys keyCount0 keyCount1 obs0' obs1' obsCount subscriberSuccess
  obtain ⟨walk⟩ := callbackWalk
  exact ⟨out, ⟨Frame.Run.append walk tail⟩, by simpa only [managerWord_toAddress] using countZero⟩

end Blanc.V4
