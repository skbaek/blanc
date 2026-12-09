import Blanc.Lift.UniswapV4.PoolManager.GasUnlock

/-!
# W12: the manager's `modifyLiquidity`, the walk's vocabulary (generated in part)

The deployed pool manager entered with the call data of
`modifyLiquidity(key, params, hookData)` on empty hook data, for a removal (a liquidity delta that
is not positive) from a pool whose hook does not run before a removal. This module holds what the
bounded gas walk of that frame reads and names; the per-step lines are in `GasModifyHeadA.lean`
and the modules after it, and the stretches composed in `GasModifyHead.lean`.

* `cw ctx o`: the call data's word at `o`; `sget W ctx k` and `tget W ctx k`: the frame's
  account's storage and transient words in `W`. Every word of the walk is a term over these.
* `Req ctx`: what the walk reads of the frame that is fixed by the call's shape (the code, a
  covered fork, the selector, the 356 bytes, the empty hook data's offset and length, no value,
  not static, and the manager as the frame's own account).
* `Facts W ctx`: the values the path's tests need, each stated as the word the `JUMPI` pops.
* The memory versions `mmK` (one per `MSTORE`), their sizes, and the words read back.

The definitions, the facts, the memory versions and the read lemmas after the hand-written head
are written by `hgen.py`/`hmk2.py` from an independent symbolic trace of the deployed bytes; the
kernel checks every statement, and the generator is not trusted.
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasModify

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager.GasUnlock (nextAt_trie jumpAt_trie)

/-! ### What the walk reads -/

/-- The call data's word at offset `o`, as `CALLDATALOAD` reads it. -/
def cw (ctx : CallContext) (o : U256) : U256 := Bytes.toU256 (ctx.calldata.sliceD o.toNat 32 0)

/-- The frame's account's storage word at `k` in `W`, as `SLOAD` reads it. -/
def sget (W : World) (ctx : CallContext) (k : U256) : U256 :=
  (Jaune.State.get W.state ctx.recipient).storage.get k

/-- The frame's account's transient word at `k` in `W`, as `TLOAD` reads it. -/
def tget (W : World) (ctx : CallContext) (k : U256) : U256 :=
  (W.transientStorage.getD ctx.recipient .empty).get k

/-- The hash of five words: a pool key's id (`PoolId.toId`, `keccak256` of the key in memory). -/
def hash5 (a b c d e : U256) : U256 :=
  keccakBytes (a.toBytes ++ b.toBytes ++ c.toBytes ++ d.toBytes ++ e.toBytes)

/-- **What the walk reads of the frame**: the certified code; a covered fork; 356 bytes of call
data whose selector is `modifyLiquidity`'s, whose hook data starts at offset `0x140` and is
empty; no value sent; a frame that is not static; and the manager as the frame's own account
(the test of `noDelegateCall` at pc `0x354c`). -/
structure Req (ctx : CallContext) : Prop where
  code : ctx.code = code
  fork : ctx.block.fork ∈ Blanc.Chain.forks
  size : ctx.calldata.length = 356
  sel : cw ctx 0x0 >>> U256.toNat 0xe0 = 0x5a6bcfda
  hookOff : cw ctx 0x124 = 0x140
  hookLen : cw ctx 0x144 = 0x0
  noValue : ctx.value = 0
  notStatic : ctx.isStatic = false
  self : ctx.recipient.toU256 = 0x4444c5dc75cb358380d2e3de08a90

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

theorem Req.sizeWord (R : Req ctx) : ctx.calldata.length.toU256 = 0x164 := by
  rw [R.size]
  rfl

/-! ### Hashing, at the walk's memory -/

theorem empty_size : Memory.empty.size = 0 := rfl

/-- The hash of the scratch space `0x00 … 0x40` is the hash of its two words. -/
theorem scratch_hash (m : Memory) (a b : U256) (ha : m.wordAt (U256.toNat 0x0) = a)
    (hb : m.wordAt (U256.toNat 0x20) = b) :
    keccakBytes (Array.sliceD m.data (U256.toNat 0x0) (U256.toNat 0x40) 0) = keccakTwoWords a b :=
  twoWords_window m 0 a b ha hb

/-- The hash of five adjacent words of memory is the hash of the five words. -/
theorem fiveWords_window (m : Memory) (i : Nat) (a b c d e : U256) (ha : m.wordAt i = a)
    (hb : m.wordAt (i + 32) = b) (hc : m.wordAt (i + 64) = c) (hd : m.wordAt (i + 96) = d)
    (he : m.wordAt (i + 128) = e) :
    keccakBytes (Array.sliceD m.data i 160 0) = hash5 a b c d e := by
  unfold hash5
  rw [← read_fst, show 160 = 32 + 32 + 32 + 32 + 32 from rfl, Memory.read_append,
    Memory.read_append, Memory.read_append, Memory.read_append, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, Memory.read_wordAt_bytes, Memory.read_wordAt_bytes,
    Memory.read_wordAt_bytes, ha, hb, hc, hd, he]

/-- The hash of the pool key in memory (`0xa0 … 0x140`) is the hash of its five words. -/
theorem key_hash (m : Memory) (a b c d e : U256) (ha : m.wordAt (U256.toNat 0xa0) = a)
    (hb : m.wordAt (U256.toNat 0xc0) = b) (hc : m.wordAt (U256.toNat 0xe0) = c)
    (hd : m.wordAt (U256.toNat 0x100) = d) (he : m.wordAt (U256.toNat 0x120) = e) :
    keccakBytes (Array.sliceD m.data (U256.toNat 0xa0) (U256.toNat 0xa0) 0) = hash5 a b c d e :=
  fiveWords_window m 160 a b c d e ha hb hc hd he


/-! ### Words and worlds the walk names -/

/-- The pool's id: the hash of the key's five words (step 350, pc `0x1547`). -/
def poolId (ctx : CallContext) : U256 :=
  (hash5 (cw ctx 0x4) (cw ctx 0x24) (cw ctx 0x44) (cw ctx 0x64) (cw ctx 0x84))

/-- The pool's storage slot, `pools[id]` (the id hashed with slot `6`) (step 360, pc `0x1554`). -/
def poolSlot (ctx : CallContext) : U256 :=
  (keccakTwoWords (poolId ctx) 0x6)

/-- The pool's first storage word (`Slot0`: price, tick, fees) (step 369, pc `0x3577`). -/
def slot0 (W : World) (ctx : CallContext) : U256 :=
  (sget W ctx (poolSlot ctx))

/-- The price in the pool's first word (its low 160 bits) (step 371, pc `0x358d`). -/
def priceWord (W : World) (ctx : CallContext) : U256 :=
  (U256.and 0xffffffffffffffffffffffffffffffffffffffff (slot0 W ctx))

/-! ### What the path tests

Each field is the word a `JUMPI` of the path pops, with the value the path needs of it. -/

/-- **What the walk needs of the call data and the world**, as the words its tests pop. -/
structure Facts (W : World) (ctx : CallContext) : Prop where
  /-- `currency0`'s word is an address (pc `0x2ed9`). -/
  c0Addr : ((cw ctx 0x4) - (U256.and (cw ctx 0x4) 0xffffffffffffffffffffffffffffffffffffffff)) = 0x0
  /-- `currency1`'s word is an address (pc `0x2efb`). -/
  c1Addr : ((cw ctx 0x24) - (U256.and (cw ctx 0x24) 0xffffffffffffffffffffffffffffffffffffffff)) =
    0x0
  /-- The fee's word is a `uint24` (pc `0x2f0f`). -/
  feeWidth : ((cw ctx 0x44) - (U256.and (cw ctx 0x44) 0xffffff)) = 0x0
  /-- The tick spacing's word is an `int24` (pc `0x2f21`). -/
  spacingWidth : ((cw ctx 0x64) - (U256.signextend 0x2 (cw ctx 0x64))) = 0x0
  /-- The hook's word is an address (pc `0x2f47`). -/
  hooksAddr : ((cw ctx 0x84) - (U256.and (cw ctx 0x84) 0xffffffffffffffffffffffffffffffffffffffff))
    = 0x0
  /-- The lower tick's word is an `int24` (pc `0x14cc`). -/
  lowerWidth : ((cw ctx 0xa4) - (U256.signextend 0x2 (cw ctx 0xa4))) = 0x0
  /-- The upper tick's word is an `int24` (pc `0x14db`). -/
  upperWidth : ((cw ctx 0xc4) - (U256.signextend 0x2 (cw ctx 0xc4))) = 0x0
  /-- The manager is unlocked: its lock flag is not zero (`TLOAD` at pc `0x1536`, test at
    `0x153b`). -/
  unlocked : (U256.eqCheck (tget W ctx
    0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23) 0) = 0x0
  /-- The pool is initialized: the price in its first word is not zero (`SLOAD` at pc `0x3577`,
    test at `0x3592`). -/
  initialized : (U256.eqCheck (priceWord W ctx) 0) = 0x0
  /-- The caller is not the pool's hook (pc `0x1586`). -/
  callerNotHook : (ctx.caller.toU256 - (U256.and (cw ctx 0x84)
    0xffffffffffffffffffffffffffffffffffffffff)) ≠ 0
  /-- The liquidity delta is not positive (pc `0x1eec`). -/
  notAdding : (U256.sgtCheck (cw ctx 0xe4) 0x0) = 0x0
  /-- The hook's address does not ask for `beforeRemoveLiquidity` (bit 9; pc `0x1f78`). -/
  noBeforeRemove : (U256.eqCheck (U256.eqCheck (U256.and (cw ctx 0x84) 0x200) 0) 0) = 0x0
  /-- The liquidity delta is an `int128` (`toInt128`, pc `0x3791`). -/
  deltaWidth : ((U256.signextend 0xf (cw ctx 0xe4)) - (cw ctx 0xe4)) = 0x0
  /-- The lower tick is below the upper tick (pc `0x15fe`). -/
  ticksOrdered : (U256.eqCheck (U256.sltCheck (U256.signextend 0x2 (cw ctx 0xa4)) (U256.signextend
    0x2 (cw ctx 0xc4))) 0) = 0x0
  /-- The lower tick is not below `MIN_TICK` (`−887272`; pc `0x1625`). -/
  lowerInRange : (U256.sltCheck (U256.signextend 0x2 (cw ctx 0xa4))
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffff27618) = 0x0
  /-- The upper tick is not above `MAX_TICK` (`887272`; pc `0x162f`). -/
  upperInRange : (U256.sgtCheck (U256.signextend 0x2 (cw ctx 0xc4)) 0xd89e8) = 0x0

/-! ### The memory the path builds -/

/-- The memory after step 3 (pc `0x5`): a word written at `0x40`. -/
def mm1 : Memory :=
  Memory.empty.write (U256.toNat 0x40) (U256.toBytes 0xa0)

theorem mm1_size : mm1.size = 96 :=
  (size_mstore empty_size (by decide) (U256.toNat 0x40) 0xa0).trans (by decide +kernel)

/-- The memory after step 146 (pc `0x2e2c`): a word written at `0x40`. -/
def mm2 : Memory :=
  mm1.write (U256.toNat 0x40) (U256.toBytes 0x140)

theorem mm2_size : mm2.size = 96 :=
  (size_mstore mm1_size (by decide) (U256.toNat 0x40) 0x140).trans (by decide +kernel)

/-- The memory after step 160 (pc `0x2edb`): a word written at `0xa0`. -/
def mm3 (ctx : CallContext) : Memory :=
  mm2.write (U256.toNat 0xa0) (U256.toBytes (cw ctx 0x4))

theorem mm3_size (ctx : CallContext) : (mm3 ctx).size = 192 :=
  (size_mstore mm2_size (by decide) (U256.toNat 0xa0) (cw ctx 0x4)).trans (by decide +kernel)

/-- The memory after step 173 (pc `0x2f00`): a word written at `0xc0`. -/
def mm4 (ctx : CallContext) : Memory :=
  (mm3 ctx).write (U256.toNat 0xc0) (U256.toBytes (cw ctx 0x24))

theorem mm4_size (ctx : CallContext) : (mm4 ctx).size = 224 :=
  (size_mstore (mm3_size ctx) (by decide) (U256.toNat 0xc0) (cw ctx 0x24)).trans (by decide +kernel)

/-- The memory after step 186 (pc `0x2f14`): a word written at `0xe0`. -/
def mm5 (ctx : CallContext) : Memory :=
  (mm4 ctx).write (U256.toNat 0xe0) (U256.toBytes (cw ctx 0x44))

theorem mm5_size (ctx : CallContext) : (mm5 ctx).size = 256 :=
  (size_mstore (mm4_size ctx) (by decide) (U256.toNat 0xe0) (cw ctx 0x44)).trans (by decide +kernel)

/-- The memory after step 199 (pc `0x2f26`): a word written at `0x100`. -/
def mm6 (ctx : CallContext) : Memory :=
  (mm5 ctx).write (U256.toNat 0x100) (U256.toBytes (cw ctx 0x64))

theorem mm6_size (ctx : CallContext) : (mm6 ctx).size = 288 :=
  (size_mstore (mm5_size ctx) (by decide) (U256.toNat 0x100) (cw ctx 0x64)).trans
    (by decide +kernel)

/-- The memory after step 212 (pc `0x2f4b`): a word written at `0x120`. -/
def mm7 (ctx : CallContext) : Memory :=
  (mm6 ctx).write (U256.toNat 0x120) (U256.toBytes (cw ctx 0x84))

theorem mm7_size (ctx : CallContext) : (mm7 ctx).size = 320 :=
  (size_mstore (mm6_size ctx) (by decide) (U256.toNat 0x120) (cw ctx 0x84)).trans
    (by decide +kernel)

/-- The memory after step 243 (pc `0x2df4`): a word written at `0x40`. -/
def mm8 (ctx : CallContext) : Memory :=
  (mm7 ctx).write (U256.toNat 0x40) (U256.toBytes 0x1c0)

theorem mm8_size (ctx : CallContext) : (mm8 ctx).size = 320 :=
  (size_mstore (mm7_size ctx) (by decide) (U256.toNat 0x40) 0x1c0).trans (by decide +kernel)

/-- The memory after step 256 (pc `0x14ce`): a word written at `0x140`. -/
def mm9 (ctx : CallContext) : Memory :=
  (mm8 ctx).write (U256.toNat 0x140) (U256.toBytes (cw ctx 0xa4))

theorem mm9_size (ctx : CallContext) : (mm9 ctx).size = 352 :=
  (size_mstore (mm8_size ctx) (by decide) (U256.toNat 0x140) (cw ctx 0xa4)).trans
    (by decide +kernel)

/-- The memory after step 269 (pc `0x14e0`): a word written at `0x160`. -/
def mm10 (ctx : CallContext) : Memory :=
  (mm9 ctx).write (U256.toNat 0x160) (U256.toBytes (cw ctx 0xc4))

theorem mm10_size (ctx : CallContext) : (mm10 ctx).size = 384 :=
  (size_mstore (mm9_size ctx) (by decide) (U256.toNat 0x160) (cw ctx 0xc4)).trans
    (by decide +kernel)

/-- The memory after step 275 (pc `0x14e8`): a word written at `0x180`. -/
def mm11 (ctx : CallContext) : Memory :=
  (mm10 ctx).write (U256.toNat 0x180) (U256.toBytes (cw ctx 0xe4))

theorem mm11_size (ctx : CallContext) : (mm11 ctx).size = 416 :=
  (size_mstore (mm10_size ctx) (by decide) (U256.toNat 0x180) (cw ctx 0xe4)).trans
    (by decide +kernel)

/-- The memory after step 281 (pc `0x14f1`): a word written at `0x1a0`. -/
def mm12 (ctx : CallContext) : Memory :=
  (mm11 ctx).write (U256.toNat 0x1a0) (U256.toBytes (cw ctx 0x104))

theorem mm12_size (ctx : CallContext) : (mm12 ctx).size = 448 :=
  (size_mstore (mm11_size ctx) (by decide) (U256.toNat 0x1a0) (cw ctx 0x104)).trans
    (by decide +kernel)

/-- The memory after step 354 (pc `0x154b`): a word written at `0x0`. -/
def mm13 (ctx : CallContext) : Memory :=
  (mm12 ctx).write (U256.toNat 0x0) (U256.toBytes (poolId ctx))

theorem mm13_size (ctx : CallContext) : (mm13 ctx).size = 448 :=
  (size_mstore (mm12_size ctx) (by decide) (U256.toNat 0x0) (poolId ctx)).trans (by decide +kernel)

/-- The memory after step 357 (pc `0x1550`): a word written at `0x20`. -/
def mm14 (ctx : CallContext) : Memory :=
  (mm13 ctx).write (U256.toNat 0x20) (U256.toBytes 0x6)

theorem mm14_size (ctx : CallContext) : (mm14 ctx).size = 448 :=
  (size_mstore (mm13_size ctx) (by decide) (U256.toNat 0x20) 0x6).trans (by decide +kernel)

/-- The memory after step 362 (pc `0x1557`): a word written at `0x80`. -/
def mm15 (ctx : CallContext) : Memory :=
  (mm14 ctx).write (U256.toNat 0x80) (U256.toBytes (poolSlot ctx))

theorem mm15_size (ctx : CallContext) : (mm15 ctx).size = 448 :=
  (size_mstore (mm14_size ctx) (by decide) (U256.toNat 0x80) (poolSlot ctx)).trans
    (by decide +kernel)

/-- The memory after step 497 (pc `0x15d2`): a word written at `0x40`. -/
def mm16 (ctx : CallContext) : Memory :=
  (mm15 ctx).write (U256.toNat 0x40) (U256.toBytes 0x280)

theorem mm16_size (ctx : CallContext) : (mm16 ctx).size = 448 :=
  (size_mstore (mm15_size ctx) (by decide) (U256.toNat 0x40) 0x280).trans (by decide +kernel)

/-- The memory after step 500 (pc `0x15d5`): a word written at `0x1c0`. -/
def mm17 (ctx : CallContext) : Memory :=
  (mm16 ctx).write (U256.toNat 0x1c0) (U256.toBytes ctx.caller.toU256)

theorem mm17_size (ctx : CallContext) : (mm17 ctx).size = 480 :=
  (size_mstore (mm16_size ctx) (by decide) (U256.toNat 0x1c0) ctx.caller.toU256).trans
    (by decide +kernel)

/-- The memory after step 505 (pc `0x15db`): a word written at `0x1e0`. -/
def mm18 (ctx : CallContext) : Memory :=
  (mm17 ctx).write (U256.toNat 0x1e0) (U256.toBytes (U256.signextend 0x2 (cw ctx 0xa4)))

theorem mm18_size (ctx : CallContext) : (mm18 ctx).size = 512 :=
  (size_mstore (mm17_size ctx) (by decide) (U256.toNat 0x1e0) (U256.signextend 0x2 (cw ctx
    0xa4))).trans (by decide +kernel)

/-- The memory after step 510 (pc `0x15e1`): a word written at `0x200`. -/
def mm19 (ctx : CallContext) : Memory :=
  (mm18 ctx).write (U256.toNat 0x200) (U256.toBytes (U256.signextend 0x2 (cw ctx 0xc4)))

theorem mm19_size (ctx : CallContext) : (mm19 ctx).size = 544 :=
  (size_mstore (mm18_size ctx) (by decide) (U256.toNat 0x200) (U256.signextend 0x2 (cw ctx
    0xc4))).trans (by decide +kernel)

/-- The memory after step 517 (pc `0x15ea`): a word written at `0x220`. -/
def mm20 (ctx : CallContext) : Memory :=
  (mm19 ctx).write (U256.toNat 0x220) (U256.toBytes (U256.signextend 0xf (U256.signextend 0xf (cw
    ctx 0xe4))))

theorem mm20_size (ctx : CallContext) : (mm20 ctx).size = 576 :=
  (size_mstore (mm19_size ctx) (by decide) (U256.toNat 0x220) (U256.signextend 0xf (U256.signextend
    0xf (cw ctx 0xe4)))).trans (by decide +kernel)

/-- The memory after step 521 (pc `0x15ef`): a word written at `0x240`. -/
def mm21 (ctx : CallContext) : Memory :=
  (mm20 ctx).write (U256.toNat 0x240) (U256.toBytes (U256.signextend 0x2 (cw ctx 0x64)))

theorem mm21_size (ctx : CallContext) : (mm21 ctx).size = 608 :=
  (size_mstore (mm20_size ctx) (by decide) (U256.toNat 0x240) (U256.signextend 0x2 (cw ctx
    0x64))).trans (by decide +kernel)

/-- The memory after step 525 (pc `0x15f4`): a word written at `0x260`. -/
def mm22 (ctx : CallContext) : Memory :=
  (mm21 ctx).write (U256.toNat 0x260) (U256.toBytes (cw ctx 0x104))

theorem mm22_size (ctx : CallContext) : (mm22 ctx).size = 640 :=
  (size_mstore (mm21_size ctx) (by decide) (U256.toNat 0x260) (cw ctx 0x104)).trans
    (by decide +kernel)

/-- The memory after step 565 (pc `0x2df4`): a word written at `0x40`. -/
def mm23 (ctx : CallContext) : Memory :=
  (mm22 ctx).write (U256.toNat 0x40) (U256.toBytes 0x300)

theorem mm23_size (ctx : CallContext) : (mm23 ctx).size = 640 :=
  (size_mstore (mm22_size ctx) (by decide) (U256.toNat 0x40) 0x300).trans (by decide +kernel)

/-- The memory after step 570 (pc `0x163f`): a word written at `0x280`. -/
def mm24 (ctx : CallContext) : Memory :=
  (mm23 ctx).write (U256.toNat 0x280) (U256.toBytes 0x0)

theorem mm24_size (ctx : CallContext) : (mm24 ctx).size = 672 :=
  (size_mstore (mm23_size ctx) (by decide) (U256.toNat 0x280) 0x0).trans (by decide +kernel)

/-- The memory after step 575 (pc `0x1645`): a word written at `0x2a0`. -/
def mm25 (ctx : CallContext) : Memory :=
  (mm24 ctx).write (U256.toNat 0x2a0) (U256.toBytes 0x0)

theorem mm25_size (ctx : CallContext) : (mm25 ctx).size = 704 :=
  (size_mstore (mm24_size ctx) (by decide) (U256.toNat 0x2a0) 0x0).trans (by decide +kernel)

/-- The memory after step 580 (pc `0x164b`): a word written at `0x2c0`. -/
def mm26 (ctx : CallContext) : Memory :=
  (mm25 ctx).write (U256.toNat 0x2c0) (U256.toBytes 0x0)

theorem mm26_size (ctx : CallContext) : (mm26 ctx).size = 736 :=
  (size_mstore (mm25_size ctx) (by decide) (U256.toNat 0x2c0) 0x0).trans (by decide +kernel)

/-- The memory after step 585 (pc `0x1651`): a word written at `0x2e0`. -/
def mm27 (ctx : CallContext) : Memory :=
  (mm26 ctx).write (U256.toNat 0x2e0) (U256.toBytes 0x0)

theorem mm27_size (ctx : CallContext) : (mm27 ctx).size = 768 :=
  (size_mstore (mm26_size ctx) (by decide) (U256.toNat 0x2e0) 0x0).trans (by decide +kernel)

/-! ### Words read back from the memory -/

theorem mm1_w40 :
    mm1.wordAt (U256.toNat 0x40) = 0xa0 :=
  wordAt_mstore _ (U256.toNat 0x40) _

theorem mm7_w40 (ctx : CallContext) :
    (mm7 ctx).wordAt (U256.toNat 0x40) = 0x140 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x100) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0xe0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0xc0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0xa0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x40) _

theorem mm12_wa0 (ctx : CallContext) :
    (mm12 ctx).wordAt (U256.toNat 0xa0) = (cw ctx 0x4) :=
  (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0x100) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0xe0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0xc0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0xa0) _

theorem mm12_wc0 (ctx : CallContext) :
    (mm12 ctx).wordAt (U256.toNat 0xc0) = (cw ctx 0x24) :=
  (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x100) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0xe0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0xc0) _

theorem mm12_we0 (ctx : CallContext) :
    (mm12 ctx).wordAt (U256.toNat 0xe0) = (cw ctx 0x44) :=
  (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x100) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0xe0) _

theorem mm12_w100 (ctx : CallContext) :
    (mm12 ctx).wordAt (U256.toNat 0x100) = (cw ctx 0x64) :=
  (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x100) _

theorem mm12_w120 (ctx : CallContext) :
    (mm12 ctx).wordAt (U256.toNat 0x120) = (cw ctx 0x84) :=
  (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x120) _

theorem mm14_w0 (ctx : CallContext) :
    (mm14 ctx).wordAt (U256.toNat 0x0) = (poolId ctx) :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem mm14_w20 (ctx : CallContext) :
    (mm14 ctx).wordAt (U256.toNat 0x20) = 0x6 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem mm15_w80 (ctx : CallContext) :
    (mm15 ctx).wordAt (U256.toNat 0x80) = (poolSlot ctx) :=
  wordAt_mstore _ (U256.toNat 0x80) _

theorem mm15_w120 (ctx : CallContext) :
    (mm15 ctx).wordAt (U256.toNat 0x120) = (cw ctx 0x84) :=
  (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x80) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (mm12_w120 ctx)

theorem mm15_w180 (ctx : CallContext) :
    (mm15 ctx).wordAt (U256.toNat 0x180) = (cw ctx 0xe4) :=
  (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x80) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x180) _

theorem mm15_w140 (ctx : CallContext) :
    (mm15 ctx).wordAt (U256.toNat 0x140) = (cw ctx 0xa4) :=
  (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x80) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x140) _

theorem mm15_w160 (ctx : CallContext) :
    (mm15 ctx).wordAt (U256.toNat 0x160) = (cw ctx 0xc4) :=
  (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x80) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x160) _

theorem mm15_w100 (ctx : CallContext) :
    (mm15 ctx).wordAt (U256.toNat 0x100) = (cw ctx 0x64) :=
  (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x80) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (mm12_w100 ctx)

theorem mm15_w1a0 (ctx : CallContext) :
    (mm15 ctx).wordAt (U256.toNat 0x1a0) = (cw ctx 0x104) :=
  (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x80) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x1a0) _

theorem mm15_w40 (ctx : CallContext) :
    (mm15 ctx).wordAt (U256.toNat 0x40) = 0x1c0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x80) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x40) _

theorem mm22_w40 (ctx : CallContext) :
    (mm22 ctx).wordAt (U256.toNat 0x40) = 0x280 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x260) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x200) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x1e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x1c0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x40) _

/-! ### The jump destinations of the path -/

theorem jd12 : jumpdestOk code (0x12 : U256).toNat = true := by decide +kernel

theorem jd144f : jumpdestOk code (0x144f : U256).toNat = true := by decide +kernel

theorem jd1488 : jumpdestOk code (0x1488 : U256).toNat = true := by decide +kernel

theorem jd14bf : jumpdestOk code (0x14bf : U256).toNat = true := by decide +kernel

theorem jd1512 : jumpdestOk code (0x1512 : U256).toNat = true := by decide +kernel

theorem jd1543 : jumpdestOk code (0x1543 : U256).toNat = true := by decide +kernel

theorem jd1562 : jumpdestOk code (0x1562 : U256).toNat = true := by decide +kernel

theorem jd1587 : jumpdestOk code (0x1587 : U256).toNat = true := by decide +kernel

theorem jd15a5 : jumpdestOk code (0x15a5 : U256).toNat = true := by decide +kernel

theorem jd163c : jumpdestOk code (0x163c : U256).toNat = true := by decide +kernel

theorem jd1ede : jumpdestOk code (0x1ede : U256).toNat = true := by decide +kernel

theorem jd1f64 : jumpdestOk code (0x1f64 : U256).toNat = true := by decide +kernel

theorem jd1f6b : jumpdestOk code (0x1f6b : U256).toNat = true := by decide +kernel

theorem jd1f73 : jumpdestOk code (0x1f73 : U256).toNat = true := by decide +kernel

theorem jd1fc8 : jumpdestOk code (0x1fc8 : U256).toNat = true := by decide +kernel

theorem jd2dda : jumpdestOk code (0x2dda : U256).toNat = true := by decide +kernel

theorem jd2e12 : jumpdestOk code (0x2e12 : U256).toNat = true := by decide +kernel

theorem jd2e81 : jumpdestOk code (0x2e81 : U256).toNat = true := by decide +kernel

theorem jd2eb8 : jumpdestOk code (0x2eb8 : U256).toNat = true := by decide +kernel

theorem jd2f4d : jumpdestOk code (0x2f4d : U256).toNat = true := by decide +kernel

theorem jd350f : jumpdestOk code (0x350f : U256).toNat = true := by decide +kernel

theorem jd3576 : jumpdestOk code (0x3576 : U256).toNat = true := by decide +kernel

theorem jd3785 : jumpdestOk code (0x3785 : U256).toNat = true := by decide +kernel

end Blanc.Lift.UniswapV4.PoolManager.GasModify
