import Blanc.Uniswap.V4.Proof.WithdrawalModifyCalldata
import Blanc.Lift.UniswapV4.PositionManager.GasCallbackContinue
import Blanc.Lift.UniswapV4.PoolManager.GasModifyHead
import Blanc.Lift.UniswapV4.PoolManager.GasModifyTicks
import Blanc.Lift.UniswapV4.PoolManager.CodeBridge

/-!
# W12: the manager's `modifyLiquidity` frame of a withdrawal, walked to the tick flags

The fourth frame of a withdrawal: the manager entered by the position manager with the call data
`Lp.modifyCalldata W t x` (what `Lp.withdrawal_opens_modify`'s last child carries), on the world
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
    (hcode : ctx.code = managerCode) (hfork : ctx.block.fork ∈ forks)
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
  exact ⟨hcode.trans PoolManager.code_eq_managerCode.symm, hfork, hsize, hsel,
    Lp.modify_cw W t x hcd 0x124 9 _ (by decide +kernel) rfl,
    Lp.modify_cw W t x hcd 0x144 10 _ (by decide +kernel) rfl, hvalue, hstatic, hself⟩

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
structure Lp.ModifyOwed (W : World) (a : Address) (t : U256) (x : Nat) (ctx : CallContext) :
    Prop where
  initialized : U256.eqCheck (priceWord (Lp.callbackWorld W a) ctx) 0 = 0x0
  small : x ≤ 2 ^ 127
  ordered : (Lp.position W t).lo.val < (Lp.position W t).hi.val
  loMin : -887272 ≤ (Lp.position W t).lo.val
  hiMax : (Lp.position W t).hi.val ≤ 887272

/-- **The head's tests pass** (`GasModify.Facts`) for the withdrawal's `modifyLiquidity` frame:
from the call data read as fields (the seven width tests, the delta's sign), the world the
callback is entered from (the manager's lock flag is `1`), the pool's hook having no removal-time
callback (`Lp.NoRemovalHook`: the caller, the position manager, is not the hook, and the hook's
address does not ask for `beforeRemoveLiquidity`), and what is owed (`Lp.ModifyOwed`). -/
theorem Lp.modify_facts {ctx : CallContext} (W : World) (a : Address) (t : U256) (x : Nat)
    (hcd : ctx.calldata = Lp.modifyCalldata W t x) (hcaller : ctx.caller = Posm.addr)
    (hrec : ctx.recipient = manager) (hquiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (O : Lp.ModifyOwed W a t x ctx) : Facts (Lp.callbackWorld W a) ctx := by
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
  · have h1 : tget (Lp.callbackWorld W a) ctx
        0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23 = 0x1 := by
      unfold tget
      rw [hrec]
      exact getD_setStorageValue_self _ _ _ _
    rw [h1]
    decide +kernel
  · rw [hcaller, w4, and_mask160_addr]
    intro h
    have e : Posm.addr = (Lp.poolKey W t).hooks :=
      Address.toU256_inj (WordBits.U256.sub_eq_zero_iff'.mp h)
    have h9 := hquiet.1
    rw [← e] at h9
    exact absurd h9 (by decide +kernel)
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
    (hcode : ctx.code = managerCode) (hfork : ctx.block.fork ∈ forks)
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

/-- Accounting and transfer conditions for the actual zero-modification CALL.
The two credit keys are those read by the deployed TAKE_PAIR decoder. -/
def Lp.ZeroModifyContinuation (W : World) (a : Address) (t : U256)
    (site : Frame.Running) (access : Nat) : Prop :=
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
  let charge := freshZeroPositionCharge V C + 52168
    + accountDeltaGas (tget checkpoints C postKey0) high
    + accountDeltaGas (tget first C postKey1) low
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
  841 + 650 + 2890093 ≤ child.checkpoint.gasLeft + (child.message.gas - charge) ∧
  child.checkpoint.gasLeft + (child.message.gas + 66200 - charge) < 2 ^ 256 ∧
  TakePairStage site.context final currency0 selected ∧
  (takePairCredit site.context final currency0 = 0 →
    TakePairStage site.context final currency1 selected) ∧
  (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call 0x2a0 0, false⟩ 0x3f52) →
    take.checkpoint.stack[1]? = some 0x413e → take.checkpoint.world = final →
    takePairCredit site.context final currency0 ≠ 0 →
    TakePairTransferWithPostedWorld take (currency0.and addrMask) posted0
      (fun world => TakePairStage site.context world currency1 selected ∧
        count world = count posted0 ∧ lowCredit world = lowCredit posted0)) ∧
  (∀ cut take, Nonempty (Frame.Run.Prefix site cut) →
    cut.pc = 0x3f51 → step cut = .ok (.spawn take ⟨.call 0x2c0 0, false⟩ 0x3f52) →
    take.checkpoint.stack[1]? = some 0x2b5 → lowCredit take.checkpoint.world = low →
    count take.checkpoint.world = (if low = 0 then 0 else 1) →
    takePairCredit site.context take.checkpoint.world currency1 ≠ 0 →
    TakePairTransferWithPostedWorld take (currency1.and addrMask) (posted1 take.checkpoint.world)
      (fun world => count world = count (posted1 take.checkpoint.world)))

private theorem zeroCallback_afterHookDisabled (h : Address) (off : hookHas h 8 = false) :
    h.toU256.and 0x100 = 0 := by
  apply U256.toNat_inj
  rw [U256.toNat_and, show (0x100 : U256).toNat = 2 ^ 8 from rfl,
    show (0 : U256).toNat = 0 from rfl]
  have bitOff : h.toU256.toNat.testBit 8 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    unfold hookHas bits at off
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
theorem Lp.withdrawal_zero_finishesCounted {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (recipient : Address)
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ forks)
    (hcd : ctx.calldata = Lp.withdrawal W t 0 recipient) (hstatic : ctx.isStatic = false)
    (hdepth : 4 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.OnHolderSide W ctx.caller t) (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t 0).info = 0)
    (hfresh : Sh W s [] Memory.empty G 0) (hG : G < 2 ^ 256)
    (grant : 76414 ≤ except64th (except64th (except64th (G - 4258) - 3690) - 23971))
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before → Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C → access ≤ 2600 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.ZeroModifyContinuation W ctx.caller t site access) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world := by
  let floor := except64th (except64th (G - 4258) - 3690)
  have eipLe (n : Nat) : except64th n ≤ n := Nat.sub_le _ _
  have subtractBound : 76414 ≤ floor - 23971 := grant.trans (eipLe _)
  have callbackMinimum : 23971 ≤ floor := by omega
  have floorLe : floor ≤ G :=
    (eipLe _).trans ((Nat.sub_le _ _).trans ((eipLe _).trans (Nat.sub_le _ _)))
  have outerMinimum : 64000 ≤ G := by omega
  refine Lp.withdrawal_finishesWithCallback W t 0 recipient hcode hfork hcd hstatic
    (by omega) hrec hlock hlocked hmgr hposm hfresh outerMinimum hG ?_
  intro callback state rec code caller value static depth block packet saved callbackFloor width fresh
  have cbFork : callback.message.context.block.fork ∈ forks := by rwa [block]
  have cbDepth : 2 ≤ callback.message.context.depthLeft := by omega
  have cbMin : 23971 ≤ callback.message.gas := callbackMinimum.trans callbackFloor
  obtain ⟨site, callbackWalk, atCall, context, _, _, child, pending, _, spawned, childFloor, _,
      _, childCaller, childRec, _, _, _, _, _, childPacket, childWorld, _, _, _, _, paid,
      access, accessBound, modeled, pendingEq⟩ :=
    Lp.callback_opens_modify (W := W) ctx.caller t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient
      code cbFork packet value (by omega) rec caller hside (Nat.zero_le _) hmgr fresh cbMin width
  have model : child = modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
      (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access := by
    simpa only [context] using modeled
  rw [model, pendingEq] at spawned
  rw [model] at childFloor childCaller childRec childPacket childWorld
  have enough := (grant.trans
    (except64th_mono (Nat.sub_le_sub_right callbackFloor 23971))).trans childFloor
  have request : PositionManager.GasCallback.Req site.context (Lp.vals W ctx.caller t 0) := by
    rw [context]
    exact Lp.callback_req W ctx.caller t 0 _ _ recipient code cbFork packet value caller
  have siteDepth : 2 ≤ site.context.depthLeft :=
    Eq.mpr (congrArg (fun c : CallContext => 2 ≤ c.depthLeft) context) cbDepth
  have siteStatic : site.context.isStatic = false := by rwa [context]
  have sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient := by
    rwa [context]
  have installed : ((Lp.callbackWorld W ctx.caller).state.get managerWord.toAddress).code =
      PoolManager.code := by
    rw [Lp.callbackWorld_state, managerWord_toAddress, PoolManager.code_eq_managerCode]
    exact hmgr
  have inputs := accounting callback state site access rec code caller value static depth block packet saved
    fresh callbackWalk atCall context accessBound spawned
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
      reserve, resumeWidth, stage0, skip0, transfer0, transfer1⟩ := inputs
  have facts : PoolManager.GasModify.Facts V C := by
    change V = Lp.callbackWorld W ctx.caller at childWorld
    rw [childWorld]
    exact Lp.modify_facts W ctx.caller t 0 childPacket childCaller childRec quiet owed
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
  obtain ⟨out, ⟨tail⟩, countZero⟩ :=
    PositionManager.GasCallback.callback_zeroModify_finishCountZero (r := site)
      (v := Lp.vals W ctx.caller t 0) (before := Lp.callbackWorld W ctx.caller)
      (L := site.state.machine.gasLeft) (acc := access) request paid siteStatic siteDepth
      installed (by rfl) flag spawned facts disabled enough live fits0 fits1
      (fun _ => zeroCallback_signedGuard old0 high) (fun _ => zeroCallback_signedGuard old1 low)
      modWord0 modWord1 keys keyCount0 keyCount1 empty0 empty1 countEmpty
      reserve resumeWidth stage0 skip0 transfer0 transfer1
  obtain ⟨walk⟩ := callbackWalk
  exact ⟨out, ⟨Frame.Run.append walk tail⟩, by simpa only [managerWord_toAddress] using countZero⟩

end Blanc.V4
