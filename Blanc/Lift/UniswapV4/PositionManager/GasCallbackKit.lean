import Blanc.Lift.UniswapV4.PositionManager.GasToCall

/-!
# W12, continued: the position manager's `unlockCallback(bytes)`, what its walk reads

The vocabulary of the gas walk of the deployed position manager's `unlockCallback(bytes)` for a
withdrawal (`GasCallback.lean`): the words the path does not fix, what it reads of the frame and
of the world, the tests it makes, and the memory it builds.

* `Vals`: the words that are variables along the path. `t` and `x` are the token and the amount
  of the decrease, read from the call data; `lockW` is the lock's transient word (the request's
  sender); `ow`, `apw`, `opw` are the storage words `_ownerOf[t]`, `getApproved[t]` and
  `isApprovedForAll[owner][sender]`; `info` is `positionInfo[t]`; `k0`, `k1`, `k2` are the three
  words of `poolKeys[poolId]`.
* `Req`: the frame (the code, a covered fork, the manager as caller, no value, and each word of
  the call data the path reads). `Reads`: the lock's word and the storage words, at the slots the
  bytecode hashes. `Facts`, `IsHolder`, `IsApproved`, `IsOperator`: the comparisons whose outcome
  selects the path.
* The memory: every `MSTORE` of the path makes a named version (`hm`, `am`, `om` before the
  approval check ends, by which of the three ways the sender is approved; `tm` after it, over
  whatever memory `m0` the check left), with its size and the words later steps read back.
  Words of memory are variables here, so sizes and reads are carried by lemmas
  (`size_mstore`, `wordAt_mstore_ne`), not by kernel evaluation.

The definitions and lemmas from the first memory version on were written by a script from an
independent Python trace of the bytes; the kernel checks each.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie lockKey managerWord)

/-! ### The words the path does not fix -/

/-- The words that are variables along the walk. -/
structure Vals where
  /-- The token id: the decrease's first parameter (call data offset `0x144`). -/
  t : U256
  /-- The liquidity to remove: the decrease's second parameter (call data offset `0x164`). -/
  x : U256
  /-- The lock's transient word: the request's sender (`TLOAD` at pc `0x4a38`). -/
  lockW : U256
  /-- `_ownerOf[t]` (`SLOAD` at pc `0x265c`). -/
  ow : U256
  /-- `getApproved[t]` (`SLOAD` at pc `0x3342`). -/
  apw : U256
  /-- `isApprovedForAll[owner][sender]` (`SLOAD` at pc `0x3326`). -/
  opw : U256
  /-- `positionInfo[t]` (`SLOAD` at pc `0x269b`). -/
  info : U256
  /-- `poolKeys[poolId]`, first word: `currency0` (`SLOAD` at pc `0x26e8`). -/
  k0 : U256
  /-- `poolKeys[poolId]`, second word: `tickSpacing | fee | currency1` (pc `0x26f6`). -/
  k1 : U256
  /-- `poolKeys[poolId]`, third word: `hooks` (`SLOAD` at pc `0x2728`). -/
  k2 : U256
  /-- The decrease's least principal of currency 0 (call data offset `0x184`): carried on the
  stack to the slippage check after the removal returns. A withdrawal with no minima has `0`. -/
  m0 : U256 := 0
  /-- The decrease's least principal of currency 1 (call data offset `0x1a4`). -/
  m1 : U256 := 0

/-- The slot of `poolKeys[poolId]`: the record's upper 200 bits, left-aligned, hashed with base
slot `10` (pc `0x26c9`). -/
def Vals.pkSlot (v : Vals) : U256 :=
  keccakTwoWords (U256.and 0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 v.info)
    0xa

/-- The slot of `isApprovedForAll[owner]`: the owner hashed with base slot `5` (pc `0x330f`). -/
def Vals.opInner (v : Vals) : U256 :=
  keccakTwoWords (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) 0x5

/-! ### What the walk reads of the frame and the world, and the tests it makes -/

/-- **What the walk reads of the frame**: the certified code, a covered fork, the manager as
caller with no value, 644 bytes of call data, and the words of it the path reads (each `w<offset>`
is the word at that offset); `v.t` is the token, `v.x` the amount of the decrease, and `v.m0`,
`v.m1` its two minima. -/
structure Req (ctx : CallContext) (v : Vals) : Prop where
  code : ctx.code = code
  fork : WalkRules ctx.block.fork
  sizeWord : ctx.calldata.length.toU256 = 0x284
  noValue : ctx.value = 0x0
  callerWord : ctx.caller.toU256 = managerWord
  w0 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x0) 32 0) = 0x91dd734600000000000000000000000000000000000000000000000000000000
  w4 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x4) 32 0) = 0x20
  w24 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x24) 32 0) = 0x240
  w44 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x44) 32 0) = 0x40
  w64 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x64) 32 0) = 0x80
  w84 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x84) 32 0) = 0x2
  wa4 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0xa4) 32 0) = 0x111000000000000000000000000000000000000000000000000000000000000
  wc4 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0xc4) 32 0) = 0x2
  we4 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0xe4) 32 0) = 0x40
  w104 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x104) 32 0) = 0x120
  w124 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x124) 32 0) = 0xc0
  w144 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x144) 32 0) = v.t
  w164 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x164) 32 0) = v.x
  w184 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x184) 32 0) = v.m0
  w1a4 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x1a4) 32 0) = v.m1
  w1c4 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x1c4) 32 0) = 0xa0
  w1e4 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x1e4) 32 0) = 0x0
  w204 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x204) 32 0) = 0x60

/-- **What the walk reads of the world**: the lock's transient word and the recipient's storage
words at the slots the bytecode hashes, each named by a field of `v`. -/
structure Reads (W : World) (ctx : CallContext) (v : Vals) : Prop where
  lock : (W.transientStorage.getD ctx.recipient .empty).get lockKey = v.lockW
  owner : (Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords v.t 0x2) = v.ow
  info : (Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords v.t 0x9) = v.info
  k0 : (Jaune.State.get W.state ctx.recipient).storage.get v.pkSlot = v.k0
  k1 : (Jaune.State.get W.state ctx.recipient).storage.get (v.pkSlot + 0x1) = v.k1
  k2 : (Jaune.State.get W.state ctx.recipient).storage.get (v.pkSlot + 0x2) = v.k2
  approved : (Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords v.t 0x4) = v.apw
  operator : (Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.lockW) v.opInner) = v.opw

/-- **The tests every path makes**: the token has an owner (pc `0x2663`), and the amount is not
negative as a signed word nor the least signed word (pc `0x5082`, `0x3e29`). -/
structure Facts (v : Vals) : Prop where
  ownerNZ : U256.eqCheck (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0 = 0x0
  xpos : U256.sltCheck v.x 0x0 = 0x0
  xmin : U256.eqCheck v.x 0x8000000000000000000000000000000000000000000000000000000000000000 = 0x0

/-- The sender is the token's owner (the comparison at pc `0x32d6` holds). -/
structure IsHolder (v : Vals) : Prop where
  own : U256.eqCheck (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff) (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) = 0x1

/-- The sender is not the owner and is the address approved for the token (pc `0x3344`). -/
structure IsApproved (v : Vals) : Prop where
  own : U256.eqCheck (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff) (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) = 0x0
  app : U256.eqCheck (U256.and v.apw 0xffffffffffffffffffffffffffffffffffffffff) (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff) = 0x1

/-- The sender is neither the owner nor the approved address, and is an operator of the owner
(the flag read at pc `0x3326`, tested at `0x4a43`). -/
structure IsOperator (v : Vals) : Prop where
  own : U256.eqCheck (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff) (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) = 0x0
  app : U256.eqCheck (U256.and v.apw 0xffffffffffffffffffffffffffffffffffffffff) (U256.and v.lockW 0xffffffffffffffffffffffffffffffffffffffff) = 0x0
  opr : U256.eqCheck (U256.and v.opw 0xff) 0 = 0x0

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {v : Vals}

/-! ### Hashing and copying, at the walk's memory -/

theorem empty_size : Memory.empty.size = 0 := rfl

/-- The hash of the scratch space `0x00 … 0x40` is the hash of its two words. -/
theorem scratch_hash (m : Memory) (a b : U256) (ha : m.wordAt (U256.toNat 0x0) = a)
    (hb : m.wordAt (U256.toNat 0x20) = b) :
    keccakBytes (Array.sliceD m.data (U256.toNat 0x0) (U256.toNat 0x40) 0) = keccakTwoWords a b :=
  twoWords_window m 0 a b ha hb

/-- A copy of no bytes leaves the memory as it was. -/
theorem write_sliceD_zero (m : Memory) (d : Nat) (cd : Bytes) (o : Nat) (n : U256)
    (hn : n.toNat = 0) : m.write d (cd.sliceD o n.toNat 0) = m := by
  rw [hn]
  rfl

/-! ### The dispatcher's comparisons before `unlockCallback`' -/

/-- The twenty-seven comparisons before `unlockCallback(bytes)`', from pc `0x28` to `0x150`: the
first twenty-seven of `GasEntry.missed`. -/
def missedCB : List (Bytes × Bytes) := GasEntry.missed.take 27

theorem missedCB_ok : GasEntry.chainOk 0x91dd7346 0x28 missedCB = true := by decide +kernel

theorem missedCB_end : GasDispatch.chainEnd 0x28 missedCB = 0x150 := by decide +kernel

theorem missedCB_length : missedCB.length = 27 := rfl

/-! ### The jump destinations of the path -/

theorem jd22 : jumpdestOk code (0x22 : U256).toNat = true := by decide +kernel

theorem jd209 : jumpdestOk code (0x209 : U256).toNat = true := by decide +kernel

theorem jd2b5 : jumpdestOk code (0x2b5 : U256).toNat = true := by decide +kernel

theorem jd2b7 : jumpdestOk code (0x2b7 : U256).toNat = true := by decide +kernel

theorem jd339 : jumpdestOk code (0x339 : U256).toNat = true := by decide +kernel

theorem jd68d : jumpdestOk code (0x68d : U256).toNat = true := by decide +kernel

theorem jd6ae : jumpdestOk code (0x6ae : U256).toNat = true := by decide +kernel

theorem jd1884 : jumpdestOk code (0x1884 : U256).toNat = true := by decide +kernel

theorem jd18b5 : jumpdestOk code (0x18b5 : U256).toNat = true := by decide +kernel

theorem jd1927 : jumpdestOk code (0x1927 : U256).toNat = true := by decide +kernel

theorem jd196f : jumpdestOk code (0x196f : U256).toNat = true := by decide +kernel

theorem jd23c0 : jumpdestOk code (0x23c0 : U256).toNat = true := by decide +kernel

theorem jd2409 : jumpdestOk code (0x2409 : U256).toNat = true := by decide +kernel

theorem jd25e3 : jumpdestOk code (0x25e3 : U256).toNat = true := by decide +kernel

theorem jd2648 : jumpdestOk code (0x2648 : U256).toNat = true := by decide +kernel

theorem jd2669 : jumpdestOk code (0x2669 : U256).toNat = true := by decide +kernel

theorem jd2678 : jumpdestOk code (0x2678 : U256).toNat = true := by decide +kernel

theorem jd26de : jumpdestOk code (0x26de : U256).toNat = true := by decide +kernel

theorem jd271c : jumpdestOk code (0x271c : U256).toNat = true := by decide +kernel

theorem jd2726 : jumpdestOk code (0x2726 : U256).toNat = true := by decide +kernel

theorem jd2734 : jumpdestOk code (0x2734 : U256).toNat = true := by decide +kernel

theorem jd2744 : jumpdestOk code (0x2744 : U256).toNat = true := by decide +kernel

theorem jd278c : jumpdestOk code (0x278c : U256).toNat = true := by decide +kernel

theorem jd32b6 : jumpdestOk code (0x32b6 : U256).toNat = true := by decide +kernel

theorem jd32c7 : jumpdestOk code (0x32c7 : U256).toNat = true := by decide +kernel

theorem jd32de : jumpdestOk code (0x32de : U256).toNat = true := by decide +kernel

theorem jd32ea : jumpdestOk code (0x32ea : U256).toNat = true := by decide +kernel

theorem jd3303 : jumpdestOk code (0x3303 : U256).toNat = true := by decide +kernel

theorem jd3325 : jumpdestOk code (0x3325 : U256).toNat = true := by decide +kernel

theorem jd332a : jumpdestOk code (0x332a : U256).toNat = true := by decide +kernel

theorem jd376b : jumpdestOk code (0x376b : U256).toNat = true := by decide +kernel

theorem jd3794 : jumpdestOk code (0x3794 : U256).toNat = true := by decide +kernel

theorem jd37fc : jumpdestOk code (0x37fc : U256).toNat = true := by decide +kernel

theorem jd3827 : jumpdestOk code (0x3827 : U256).toNat = true := by decide +kernel

theorem jd3846 : jumpdestOk code (0x3846 : U256).toNat = true := by decide +kernel

theorem jd385c : jumpdestOk code (0x385c : U256).toNat = true := by decide +kernel

theorem jd3e06 : jumpdestOk code (0x3e06 : U256).toNat = true := by decide +kernel

theorem jd42ac : jumpdestOk code (0x42ac : U256).toNat = true := by decide +kernel

theorem jd43f9 : jumpdestOk code (0x43f9 : U256).toNat = true := by decide +kernel

theorem jd444a : jumpdestOk code (0x444a : U256).toNat = true := by decide +kernel

theorem jd49cc : jumpdestOk code (0x49cc : U256).toNat = true := by decide +kernel

theorem jd4a0e : jumpdestOk code (0x4a0e : U256).toNat = true := by decide +kernel

theorem jd4a42 : jumpdestOk code (0x4a42 : U256).toNat = true := by decide +kernel

theorem jd4a65 : jumpdestOk code (0x4a65 : U256).toNat = true := by decide +kernel

theorem jd4a6d : jumpdestOk code (0x4a6d : U256).toNat = true := by decide +kernel

theorem jd507e : jumpdestOk code (0x507e : U256).toNat = true := by decide +kernel

theorem jd56fc : jumpdestOk code (0x56fc : U256).toNat = true := by decide +kernel

theorem jd570d : jumpdestOk code (0x570d : U256).toNat = true := by decide +kernel

theorem jd5762 : jumpdestOk code (0x5762 : U256).toNat = true := by decide +kernel

/-! ### The memory the path builds -/

/-- The memory after step 2 (pc `0x4`): `0x80` written at `0x40`. -/
def hm1 : Memory :=
  Memory.empty.write (U256.toNat 0x40) (U256.toBytes 0x80)

theorem hm1_size : hm1.size = 96 :=
  (size_mstore empty_size (by decide) (U256.toNat 0x40) 0x80).trans (by decide +kernel)

/-- The memory after step 598 (pc `0x264a`): `v.t` written at `0x0`. -/
def hm2 (v : Vals) : Memory :=
  hm1.write (U256.toNat 0x0) (U256.toBytes v.t)

theorem hm2_size (v : Vals) : (hm2 v).size = 96 :=
  (size_mstore hm1_size (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 601 (pc `0x264f`): `0x2` written at `0x20`. -/
def hm3 (v : Vals) : Memory :=
  (hm2 v).write (U256.toNat 0x20) (U256.toBytes 0x2)

theorem hm3_size (v : Vals) : (hm3 v).size = 96 :=
  (size_mstore (hm2_size v) (by decide) (U256.toNat 0x20) 0x2).trans (by decide +kernel)

/-- The memory after step 650 (pc `0x3330`): `v.t` written at `0x0`. -/
def am4 (v : Vals) : Memory :=
  (hm3 v).write (U256.toNat 0x0) (U256.toBytes v.t)

theorem am4_size (v : Vals) : (am4 v).size = 96 :=
  (size_mstore (hm3_size v) (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 653 (pc `0x3335`): `0x4` written at `0x20`. -/
def am5 (v : Vals) : Memory :=
  (am4 v).write (U256.toNat 0x20) (U256.toBytes 0x4)

theorem am5_size (v : Vals) : (am5 v).size = 96 :=
  (size_mstore (am4_size v) (by decide) (U256.toNat 0x20) 0x4).trans (by decide +kernel)

/-- The memory after step 650 (pc `0x3330`): `v.t` written at `0x0`. -/
def om4 (v : Vals) : Memory :=
  (hm3 v).write (U256.toNat 0x0) (U256.toBytes v.t)

theorem om4_size (v : Vals) : (om4 v).size = 96 :=
  (size_mstore (hm3_size v) (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 653 (pc `0x3335`): `0x4` written at `0x20`. -/
def om5 (v : Vals) : Memory :=
  (om4 v).write (U256.toNat 0x20) (U256.toBytes 0x4)

theorem om5_size (v : Vals) : (om5 v).size = 96 :=
  (size_mstore (om4_size v) (by decide) (U256.toNat 0x20) 0x4).trans (by decide +kernel)

/-- The memory after step 692 (pc `0x264a`): `v.t` written at `0x0`. -/
def om6 (v : Vals) : Memory :=
  (om5 v).write (U256.toNat 0x0) (U256.toBytes v.t)

theorem om6_size (v : Vals) : (om6 v).size = 96 :=
  (size_mstore (om5_size v) (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 695 (pc `0x264f`): `0x2` written at `0x20`. -/
def om7 (v : Vals) : Memory :=
  (om6 v).write (U256.toNat 0x20) (U256.toBytes 0x2)

theorem om7_size (v : Vals) : (om7 v).size = 96 :=
  (size_mstore (om6_size v) (by decide) (U256.toNat 0x20) 0x2).trans (by decide +kernel)

/-- The memory after step 723 (pc `0x3306`): `(U256.and (U256.and v.ow
  0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff)` written
  at `0x0`. -/
def om8 (v : Vals) : Memory :=
  (om7 v).write (U256.toNat 0x0) (U256.toBytes (U256.and (U256.and v.ow
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff))

theorem om8_size (v : Vals) : (om8 v).size = 96 :=
  (size_mstore (om7_size v) (by decide) (U256.toNat 0x0) (U256.and (U256.and v.ow
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff)).trans
    (by decide +kernel)

/-- The memory after step 726 (pc `0x330b`): `0x5` written at `0x20`. -/
def om9 (v : Vals) : Memory :=
  (om8 v).write (U256.toNat 0x20) (U256.toBytes 0x5)

theorem om9_size (v : Vals) : (om9 v).size = 96 :=
  (size_mstore (om8_size v) (by decide) (U256.toNat 0x20) 0x5).trans (by decide +kernel)

/-- The memory after step 738 (pc `0x331b`): `(U256.and 0xffffffffffffffffffffffffffffffffffffffff
  v.lockW)` written at `0x0`. -/
def om10 (v : Vals) : Memory :=
  (om9 v).write (U256.toNat 0x0) (U256.toBytes (U256.and 0xffffffffffffffffffffffffffffffffffffffff
    v.lockW))

theorem om10_size (v : Vals) : (om10 v).size = 96 :=
  (size_mstore (om9_size v) (by decide) (U256.toNat 0x0) (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.lockW)).trans (by decide +kernel)

/-- The memory after step 740 (pc `0x331e`): `v.opInner` written at `0x20`. -/
def om11 (v : Vals) : Memory :=
  (om10 v).write (U256.toNat 0x20) (U256.toBytes v.opInner)

theorem om11_size (v : Vals) : (om11 v).size = 96 :=
  (size_mstore (om10_size v) (by decide) (U256.toNat 0x20) v.opInner).trans (by decide +kernel)

/-- The memory after step 696 (pc `0x6a7`): `0x120` written at `0x40`. -/
def tm1 (m0 : Memory) : Memory :=
  m0.write (U256.toNat 0x40) (U256.toBytes 0x120)

theorem tm1_size (m0 : Memory) (h0 : m0.size = 96) : (tm1 m0).size = 96 :=
  (size_mstore h0 (by decide) (U256.toNat 0x40) 0x120).trans (by decide +kernel)

/-- The memory after step 701 (pc `0x267b`): `0x0` written at `0x80`. -/
def tm2 (m0 : Memory) : Memory :=
  (tm1 m0).write (U256.toNat 0x80) (U256.toBytes 0x0)

theorem tm2_size (m0 : Memory) (h0 : m0.size = 96) : (tm2 m0).size = 160 :=
  (size_mstore (tm1_size m0 h0) (by decide) (U256.toNat 0x80) 0x0).trans (by decide +kernel)

/-- The memory after step 706 (pc `0x2681`): `0x0` written at `0xa0`. -/
def tm3 (m0 : Memory) : Memory :=
  (tm2 m0).write (U256.toNat 0xa0) (U256.toBytes 0x0)

theorem tm3_size (m0 : Memory) (h0 : m0.size = 96) : (tm3 m0).size = 192 :=
  (size_mstore (tm2_size m0 h0) (by decide) (U256.toNat 0xa0) 0x0).trans (by decide +kernel)

/-- The memory after step 711 (pc `0x2687`): `0x0` written at `0xc0`. -/
def tm4 (m0 : Memory) : Memory :=
  (tm3 m0).write (U256.toNat 0xc0) (U256.toBytes 0x0)

theorem tm4_size (m0 : Memory) (h0 : m0.size = 96) : (tm4 m0).size = 224 :=
  (size_mstore (tm3_size m0 h0) (by decide) (U256.toNat 0xc0) 0x0).trans (by decide +kernel)

/-- The memory after step 716 (pc `0x268d`): `0x0` written at `0xe0`. -/
def tm5 (m0 : Memory) : Memory :=
  (tm4 m0).write (U256.toNat 0xe0) (U256.toBytes 0x0)

theorem tm5_size (m0 : Memory) (h0 : m0.size = 96) : (tm5 m0).size = 256 :=
  (size_mstore (tm4_size m0 h0) (by decide) (U256.toNat 0xe0) 0x0).trans (by decide +kernel)

/-- The memory after step 718 (pc `0x268f`): `0x0` written at `0x100`. -/
def tm6 (m0 : Memory) : Memory :=
  (tm5 m0).write (U256.toNat 0x100) (U256.toBytes 0x0)

theorem tm6_size (m0 : Memory) (h0 : m0.size = 96) : (tm6 m0).size = 288 :=
  (size_mstore (tm5_size m0 h0) (by decide) (U256.toNat 0x100) 0x0).trans (by decide +kernel)

/-- The memory after step 720 (pc `0x2691`): `v.t` written at `0x0`. -/
def tm7 (m0 : Memory) (v : Vals) : Memory :=
  (tm6 m0).write (U256.toNat 0x0) (U256.toBytes v.t)

theorem tm7_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm7 m0 v).size = 288 :=
  (size_mstore (tm6_size m0 h0) (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 723 (pc `0x2696`): `0x9` written at `0x20`. -/
def tm8 (m0 : Memory) (v : Vals) : Memory :=
  (tm7 m0 v).write (U256.toNat 0x20) (U256.toBytes 0x9)

theorem tm8_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm8 m0 v).size = 288 :=
  (size_mstore (tm7_size m0 v h0) (by decide) (U256.toNat 0x20) 0x9).trans (by decide +kernel)

/-- The memory after step 732 (pc `0x26c0`): `(U256.and
  0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 v.info)` written at `0x0`. -/
def tm9 (m0 : Memory) (v : Vals) : Memory :=
  (tm8 m0 v).write (U256.toNat 0x0) (U256.toBytes (U256.and
    0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 v.info))

theorem tm9_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm9 m0 v).size = 288 :=
  (size_mstore (tm8_size m0 v h0) (by decide) (U256.toNat 0x0) (U256.and
    0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 v.info)).trans
    (by decide +kernel)

/-- The memory after step 735 (pc `0x26c5`): `0xa` written at `0x20`. -/
def tm10 (m0 : Memory) (v : Vals) : Memory :=
  (tm9 m0 v).write (U256.toNat 0x20) (U256.toBytes 0xa)

theorem tm10_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm10 m0 v).size = 288 :=
  (size_mstore (tm9_size m0 v h0) (by decide) (U256.toNat 0x20) 0xa).trans (by decide +kernel)

/-- The memory after step 763 (pc `0x6a7`): `0x1c0` written at `0x40`. -/
def tm11 (m0 : Memory) (v : Vals) : Memory :=
  (tm10 m0 v).write (U256.toNat 0x40) (U256.toBytes 0x1c0)

theorem tm11_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm11 m0 v).size = 288 :=
  (size_mstore (tm10_size m0 v h0) (by decide) (U256.toNat 0x40) 0x1c0).trans (by decide +kernel)

/-- The memory after step 775 (pc `0x26eb`): `(U256.and v.k0
  0xffffffffffffffffffffffffffffffffffffffff)` written at `0x120`. -/
def tm12 (m0 : Memory) (v : Vals) : Memory :=
  (tm11 m0 v).write (U256.toNat 0x120) (U256.toBytes (U256.and v.k0
    0xffffffffffffffffffffffffffffffffffffffff))

theorem tm12_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm12 m0 v).size = 320 :=
  (size_mstore (tm11_size m0 v h0) (by decide) (U256.toNat 0x120) (U256.and v.k0
    0xffffffffffffffffffffffffffffffffffffffff)).trans (by decide +kernel)

/-- The memory after step 792 (pc `0x2705`): `(U256.and v.k1
  0xffffffffffffffffffffffffffffffffffffffff)` written at `0x140`. -/
def tm13 (m0 : Memory) (v : Vals) : Memory :=
  (tm12 m0 v).write (U256.toNat 0x140) (U256.toBytes (U256.and v.k1
    0xffffffffffffffffffffffffffffffffffffffff))

theorem tm13_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm13 m0 v).size = 352 :=
  (size_mstore (tm12_size m0 v h0) (by decide) (U256.toNat 0x140) (U256.and v.k1
    0xffffffffffffffffffffffffffffffffffffffff)).trans (by decide +kernel)

/-- The memory after step 801 (pc `0x2713`): `(U256.and (v.k1 >>> U256.toNat 0xa0) 0xffffff)`
  written at `0x160`. -/
def tm14 (m0 : Memory) (v : Vals) : Memory :=
  (tm13 m0 v).write (U256.toNat 0x160) (U256.toBytes (U256.and (v.k1 >>> U256.toNat 0xa0) 0xffffff))

theorem tm14_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm14 m0 v).size = 384 :=
  (size_mstore (tm13_size m0 v h0) (by decide) (U256.toNat 0x160) (U256.and (v.k1 >>> U256.toNat
    0xa0) 0xffffff)).trans (by decide +kernel)

/-- The memory after step 814 (pc `0x2724`): `(U256.signextend 0x2 (U256.signextend 0x2 (v.k1 >>>
  U256.toNat 0xb8)))` written at `0x180`. -/
def tm15 (m0 : Memory) (v : Vals) : Memory :=
  (tm14 m0 v).write (U256.toNat 0x180) (U256.toBytes (U256.signextend 0x2 (U256.signextend 0x2
    (v.k1 >>> U256.toNat 0xb8))))

theorem tm15_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm15 m0 v).size = 416 :=
  (size_mstore (tm14_size m0 v h0) (by decide) (U256.toNat 0x180) (U256.signextend 0x2
    (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8)))).trans (by decide +kernel)

/-- The memory after step 837 (pc `0x2742`): `(U256.and 0xffffffffffffffffffffffffffffffffffffffff
  (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.k2))` written at `0x1a0`. -/
def tm16 (m0 : Memory) (v : Vals) : Memory :=
  (tm15 m0 v).write (U256.toNat 0x1a0) (U256.toBytes (U256.and
    0xffffffffffffffffffffffffffffffffffffffff (U256.and 0xffffffffffffffffffffffffffffffffffffffff
    v.k2)))

theorem tm16_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm16 m0 v).size = 448 :=
  (size_mstore (tm15_size m0 v h0) (by decide) (U256.toNat 0x1a0) (U256.and
    0xffffffffffffffffffffffffffffffffffffffff (U256.and 0xffffffffffffffffffffffffffffffffffffffff
    v.k2))).trans (by decide +kernel)

/-- The memory after step 911 (pc `0x6ed`): `0x240` written at `0x40`. -/
def tm17 (m0 : Memory) (v : Vals) : Memory :=
  (tm16 m0 v).write (U256.toNat 0x40) (U256.toBytes 0x240)

theorem tm17_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm17 m0 v).size = 448 :=
  (size_mstore (tm16_size m0 v h0) (by decide) (U256.toNat 0x40) 0x240).trans (by decide +kernel)

/-- The memory after step 923 (pc `0x5717`): `(U256.signextend 0x2 (v.info >>> U256.toNat 0x8))`
  written at `0x1c0`. -/
def tm18 (m0 : Memory) (v : Vals) : Memory :=
  (tm17 m0 v).write (U256.toNat 0x1c0) (U256.toBytes (U256.signextend 0x2 (v.info >>> U256.toNat
    0x8)))

theorem tm18_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm18 m0 v).size = 480 :=
  (size_mstore (tm17_size m0 v h0) (by decide) (U256.toNat 0x1c0) (U256.signextend 0x2 (v.info >>>
    U256.toNat 0x8))).trans (by decide +kernel)

/-- The memory after step 934 (pc `0x5724`): `(U256.signextend 0x2 (v.info >>> U256.toNat 0x20))`
  written at `0x1e0`. -/
def tm19 (m0 : Memory) (v : Vals) : Memory :=
  (tm18 m0 v).write (U256.toNat 0x1e0) (U256.toBytes (U256.signextend 0x2 (v.info >>> U256.toNat
    0x20)))

theorem tm19_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm19 m0 v).size = 512 :=
  (size_mstore (tm18_size m0 v h0) (by decide) (U256.toNat 0x1e0) (U256.signextend 0x2 (v.info >>>
    U256.toNat 0x20))).trans (by decide +kernel)

/-- The memory after step 939 (pc `0x5729`): `(0x0 - v.x)` written at `0x200`. -/
def tm20 (m0 : Memory) (v : Vals) : Memory :=
  (tm19 m0 v).write (U256.toNat 0x200) (U256.toBytes (0x0 - v.x))

theorem tm20_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm20 m0 v).size = 544 :=
  (size_mstore (tm19_size m0 v h0) (by decide) (U256.toNat 0x200) (0x0 - v.x)).trans
    (by decide +kernel)

/-- The memory after step 944 (pc `0x572f`): `v.t` written at `0x220`. -/
def tm21 (m0 : Memory) (v : Vals) : Memory :=
  (tm20 m0 v).write (U256.toNat 0x220) (U256.toBytes v.t)

theorem tm21_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm21 m0 v).size = 576 :=
  (size_mstore (tm20_size m0 v h0) (by decide) (U256.toNat 0x220) v.t).trans (by decide +kernel)

/-- The memory after step 954 (pc `0x5759`):
  `0x5a6bcfda00000000000000000000000000000000000000000000000000000000` written at `0x240`. -/
def tm22 (m0 : Memory) (v : Vals) : Memory :=
  (tm21 m0 v).write (U256.toNat 0x240) (U256.toBytes
    0x5a6bcfda00000000000000000000000000000000000000000000000000000000)

theorem tm22_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm22 m0 v).size = 608 :=
  (size_mstore (tm21_size m0 v h0) (by decide) (U256.toNat 0x240)
    0x5a6bcfda00000000000000000000000000000000000000000000000000000000).trans (by decide +kernel)

/-- The memory after step 982 (pc `0x441a`): `(U256.and (U256.and v.k0
  0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff)` written
  at `0x244`. -/
def tm23 (m0 : Memory) (v : Vals) : Memory :=
  (tm22 m0 v).write (U256.toNat 0x244) (U256.toBytes (U256.and (U256.and v.k0
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff))

theorem tm23_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm23 m0 v).size = 640 :=
  (size_mstore (tm22_size m0 v h0) (by decide) (U256.toNat 0x244) (U256.and (U256.and v.k0
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff)).trans
    (by decide +kernel)

/-- The memory after step 992 (pc `0x4426`): `(U256.and (U256.and v.k1
  0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff)` written
  at `0x264`. -/
def tm24 (m0 : Memory) (v : Vals) : Memory :=
  (tm23 m0 v).write (U256.toNat 0x264) (U256.toBytes (U256.and (U256.and v.k1
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff))

theorem tm24_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm24 m0 v).size = 672 :=
  (size_mstore (tm23_size m0 v h0) (by decide) (U256.toNat 0x264) (U256.and (U256.and v.k1
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff)).trans
    (by decide +kernel)

/-- The memory after step 1002 (pc `0x4435`): `(U256.and (U256.and (v.k1 >>> U256.toNat 0xa0)
  0xffffff) 0xffffff)` written at `0x284`. -/
def tm25 (m0 : Memory) (v : Vals) : Memory :=
  (tm24 m0 v).write (U256.toNat 0x284) (U256.toBytes (U256.and (U256.and (v.k1 >>> U256.toNat 0xa0)
    0xffffff) 0xffffff))

theorem tm25_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm25 m0 v).size = 704 :=
  (size_mstore (tm24_size m0 v h0) (by decide) (U256.toNat 0x284) (U256.and (U256.and (v.k1 >>>
    U256.toNat 0xa0) 0xffffff) 0xffffff)).trans (by decide +kernel)

/-- The memory after step 1012 (pc `0x4442`): `(U256.signextend 0x2 (U256.signextend 0x2
  (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8))))` written at `0x2a4`. -/
def tm26 (m0 : Memory) (v : Vals) : Memory :=
  (tm25 m0 v).write (U256.toNat 0x2a4) (U256.toBytes (U256.signextend 0x2 (U256.signextend 0x2
    (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8)))))

theorem tm26_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm26 m0 v).size = 736 :=
  (size_mstore (tm25_size m0 v h0) (by decide) (U256.toNat 0x2a4) (U256.signextend 0x2
    (U256.signextend 0x2 (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8))))).trans
    (by decide +kernel)

/-- The memory after step 1018 (pc `0x4448`): `(U256.and (U256.and
  0xffffffffffffffffffffffffffffffffffffffff (U256.and 0xffffffffffffffffffffffffffffffffffffffff
  v.k2)) 0xffffffffffffffffffffffffffffffffffffffff)` written at `0x2c4`. -/
def tm27 (m0 : Memory) (v : Vals) : Memory :=
  (tm26 m0 v).write (U256.toNat 0x2c4) (U256.toBytes (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff (U256.and 0xffffffffffffffffffffffffffffffffffffffff
    v.k2)) 0xffffffffffffffffffffffffffffffffffffffff))

theorem tm27_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm27 m0 v).size = 768 :=
  (size_mstore (tm26_size m0 v h0) (by decide) (U256.toNat 0x2c4) (U256.and (U256.and
    0xffffffffffffffffffffffffffffffffffffffff (U256.and 0xffffffffffffffffffffffffffffffffffffffff
    v.k2)) 0xffffffffffffffffffffffffffffffffffffffff)).trans (by decide +kernel)

/-- The memory after step 1028 (pc `0x4454`): `(U256.signextend 0x2 (U256.signextend 0x2 (v.info
  >>> U256.toNat 0x8)))` written at `0x2e4`. -/
def tm28 (m0 : Memory) (v : Vals) : Memory :=
  (tm27 m0 v).write (U256.toNat 0x2e4) (U256.toBytes (U256.signextend 0x2 (U256.signextend 0x2
    (v.info >>> U256.toNat 0x8))))

theorem tm28_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm28 m0 v).size = 800 :=
  (size_mstore (tm27_size m0 v h0) (by decide) (U256.toNat 0x2e4) (U256.signextend 0x2
    (U256.signextend 0x2 (v.info >>> U256.toNat 0x8)))).trans (by decide +kernel)

/-- The memory after step 1038 (pc `0x4461`): `(U256.signextend 0x2 (U256.signextend 0x2 (v.info
  >>> U256.toNat 0x20)))` written at `0x304`. -/
def tm29 (m0 : Memory) (v : Vals) : Memory :=
  (tm28 m0 v).write (U256.toNat 0x304) (U256.toBytes (U256.signextend 0x2 (U256.signextend 0x2
    (v.info >>> U256.toNat 0x20))))

theorem tm29_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm29 m0 v).size = 832 :=
  (size_mstore (tm28_size m0 v h0) (by decide) (U256.toNat 0x304) (U256.signextend 0x2
    (U256.signextend 0x2 (v.info >>> U256.toNat 0x20)))).trans (by decide +kernel)

/-- The memory after step 1046 (pc `0x446b`): `(0x0 - v.x)` written at `0x324`. -/
def tm30 (m0 : Memory) (v : Vals) : Memory :=
  (tm29 m0 v).write (U256.toNat 0x324) (U256.toBytes (0x0 - v.x))

theorem tm30_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm30 m0 v).size = 864 :=
  (size_mstore (tm29_size m0 v h0) (by decide) (U256.toNat 0x324) (0x0 - v.x)).trans
    (by decide +kernel)

/-- The memory after step 1052 (pc `0x4473`): `v.t` written at `0x344`. -/
def tm31 (m0 : Memory) (v : Vals) : Memory :=
  (tm30 m0 v).write (U256.toNat 0x344) (U256.toBytes v.t)

theorem tm31_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm31 m0 v).size = 896 :=
  (size_mstore (tm30_size m0 v h0) (by decide) (U256.toNat 0x344) v.t).trans (by decide +kernel)

/-- The memory after step 1057 (pc `0x447a`): `0x140` written at `0x364`. -/
def tm32 (m0 : Memory) (v : Vals) : Memory :=
  (tm31 m0 v).write (U256.toNat 0x364) (U256.toBytes 0x140)

theorem tm32_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm32 m0 v).size = 928 :=
  (size_mstore (tm31_size m0 v h0) (by decide) (U256.toNat 0x364) 0x140).trans (by decide +kernel)

/-- The memory after step 1072 (pc `0x23ec`): `0x0` written at `0x384`. -/
def tm33 (m0 : Memory) (v : Vals) : Memory :=
  (tm32 m0 v).write (U256.toNat 0x384) (U256.toBytes 0x0)

theorem tm33_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm33 m0 v).size = 960 :=
  (size_mstore (tm32_size m0 v h0) (by decide) (U256.toNat 0x384) 0x0).trans (by decide +kernel)

/-- The memory after step 1083 (pc `0x23f7`): `0x0` written at `0x3a4`. -/
def tm34 (m0 : Memory) (v : Vals) : Memory :=
  (tm33 m0 v).write (U256.toNat 0x3a4) (U256.toBytes 0x0)

theorem tm34_size (m0 : Memory) (v : Vals) (h0 : m0.size = 96) : (tm34 m0 v).size = 992 :=
  (size_mstore (tm33_size m0 v h0) (by decide) (U256.toNat 0x3a4) 0x0).trans (by decide +kernel)

theorem hm3_w0 (v : Vals) :
    (hm3 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem hm3_w20 (v : Vals) :
    (hm3 v).wordAt (U256.toNat 0x20) = 0x2 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem hm3_w40 (v : Vals) :
    (hm3 v).wordAt (U256.toNat 0x40) = 0x80 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x40) _

theorem am5_w0 (v : Vals) :
    (am5 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem am5_w20 (v : Vals) :
    (am5 v).wordAt (U256.toNat 0x20) = 0x4 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem am5_w40 (v : Vals) :
    (am5 v).wordAt (U256.toNat 0x40) = 0x80 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (hm3_w40 v)

theorem om5_w0 (v : Vals) :
    (om5 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem om5_w20 (v : Vals) :
    (om5 v).wordAt (U256.toNat 0x20) = 0x4 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem om7_w0 (v : Vals) :
    (om7 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem om7_w20 (v : Vals) :
    (om7 v).wordAt (U256.toNat 0x20) = 0x2 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem om9_w0 (v : Vals) :
    (om9 v).wordAt (U256.toNat 0x0) = (U256.and (U256.and v.ow
      0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem om9_w20 (v : Vals) :
    (om9 v).wordAt (U256.toNat 0x20) = 0x5 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem om11_w0 (v : Vals) :
    (om11 v).wordAt (U256.toNat 0x0) = (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.lockW) :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem om11_w20 (v : Vals) :
    (om11 v).wordAt (U256.toNat 0x20) = v.opInner :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem om11_w40 (v : Vals) :
    (om11 v).wordAt (U256.toNat 0x40) = 0x80 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (hm3_w40 v)

theorem tm8_w0 (m0 : Memory) (v : Vals) :
    (tm8 m0 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem tm8_w20 (m0 : Memory) (v : Vals) :
    (tm8 m0 v).wordAt (U256.toNat 0x20) = 0x9 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem tm10_w0 (m0 : Memory) (v : Vals) :
    (tm10 m0 v).wordAt (U256.toNat 0x0) = (U256.and
      0xffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000 v.info) :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem tm10_w20 (m0 : Memory) (v : Vals) :
    (tm10 m0 v).wordAt (U256.toNat 0x20) = 0xa :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem tm10_w40 (m0 : Memory) (v : Vals) :
    (tm10 m0 v).wordAt (U256.toNat 0x40) = 0x120 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x100) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0xe0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0xc0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0xa0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x80) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x40) _

theorem tm16_w40 (m0 : Memory) (v : Vals) :
    (tm16 m0 v).wordAt (U256.toNat 0x40) = 0x1c0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x40) _

theorem tm21_w40 (m0 : Memory) (v : Vals) :
    (tm21 m0 v).wordAt (U256.toNat 0x40) = 0x240 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x200) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x1e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x1c0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x40) _

theorem tm22_w120 (m0 : Memory) (v : Vals) :
    (tm22 m0 v).wordAt (U256.toNat 0x120) = (U256.and v.k0
      0xffffffffffffffffffffffffffffffffffffffff) :=
  (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x200) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x1e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x1c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x120) _

theorem tm23_w140 (m0 : Memory) (v : Vals) :
    (tm23 m0 v).wordAt (U256.toNat 0x140) = (U256.and v.k1
      0xffffffffffffffffffffffffffffffffffffffff) :=
  (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x244) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x200) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x1e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x1c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x140) _

theorem tm24_w160 (m0 : Memory) (v : Vals) :
    (tm24 m0 v).wordAt (U256.toNat 0x160) = (U256.and (v.k1 >>> U256.toNat 0xa0) 0xffffff) :=
  (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x264) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x244) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x200) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x1e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x1c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x160) _

theorem tm25_w180 (m0 : Memory) (v : Vals) :
    (tm25 m0 v).wordAt (U256.toNat 0x180) = (U256.signextend 0x2 (U256.signextend 0x2 (v.k1 >>>
      U256.toNat 0xb8))) :=
  (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x284) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x264) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x244) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x200) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x1e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x1c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x180) _

theorem tm26_w1a0 (m0 : Memory) (v : Vals) :
    (tm26 m0 v).wordAt (U256.toNat 0x1a0) = (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.k2)) :=
  (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x2a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x284) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x264) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x244) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x200) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x1e0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x1c0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1a0) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x1a0) _

theorem tm27_w1c0 (m0 : Memory) (v : Vals) :
    (tm27 m0 v).wordAt (U256.toNat 0x1c0) = (U256.signextend 0x2 (v.info >>> U256.toNat 0x8)) :=
  (wordAt_mstore_ne _ (U256.toNat 0x1c0) (U256.toNat 0x2c4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1c0) (U256.toNat 0x2a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1c0) (U256.toNat 0x284) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1c0) (U256.toNat 0x264) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1c0) (U256.toNat 0x244) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1c0) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1c0) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1c0) (U256.toNat 0x200) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1c0) (U256.toNat 0x1e0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x1c0) _

theorem tm28_w1e0 (m0 : Memory) (v : Vals) :
    (tm28 m0 v).wordAt (U256.toNat 0x1e0) = (U256.signextend 0x2 (v.info >>> U256.toNat 0x20)) :=
  (wordAt_mstore_ne _ (U256.toNat 0x1e0) (U256.toNat 0x2e4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1e0) (U256.toNat 0x2c4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1e0) (U256.toNat 0x2a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1e0) (U256.toNat 0x284) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1e0) (U256.toNat 0x264) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1e0) (U256.toNat 0x244) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1e0) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1e0) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x1e0) (U256.toNat 0x200) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x1e0) _

theorem tm29_w200 (m0 : Memory) (v : Vals) :
    (tm29 m0 v).wordAt (U256.toNat 0x200) = (0x0 - v.x) :=
  (wordAt_mstore_ne _ (U256.toNat 0x200) (U256.toNat 0x304) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x200) (U256.toNat 0x2e4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x200) (U256.toNat 0x2c4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x200) (U256.toNat 0x2a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x200) (U256.toNat 0x284) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x200) (U256.toNat 0x264) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x200) (U256.toNat 0x244) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x200) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x200) (U256.toNat 0x220) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x200) _

theorem tm30_w220 (m0 : Memory) (v : Vals) :
    (tm30 m0 v).wordAt (U256.toNat 0x220) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x220) (U256.toNat 0x324) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x220) (U256.toNat 0x304) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x220) (U256.toNat 0x2e4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x220) (U256.toNat 0x2c4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x220) (U256.toNat 0x2a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x220) (U256.toNat 0x284) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x220) (U256.toNat 0x264) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x220) (U256.toNat 0x244) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x220) (U256.toNat 0x240) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x220) _

theorem tm34_w244 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x244) = (U256.and (U256.and v.k0
      0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) :=
  (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x364) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x344) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x324) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x304) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x2e4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x2c4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x2a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x284) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x244) (U256.toNat 0x264) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x244) _

theorem tm34_w264 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x264) = (U256.and (U256.and v.k1
      0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) :=
  (wordAt_mstore_ne _ (U256.toNat 0x264) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x264) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x264) (U256.toNat 0x364) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x264) (U256.toNat 0x344) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x264) (U256.toNat 0x324) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x264) (U256.toNat 0x304) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x264) (U256.toNat 0x2e4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x264) (U256.toNat 0x2c4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x264) (U256.toNat 0x2a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x264) (U256.toNat 0x284) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x264) _

theorem tm34_w284 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x284) = (U256.and (U256.and (v.k1 >>> U256.toNat 0xa0)
      0xffffff) 0xffffff) :=
  (wordAt_mstore_ne _ (U256.toNat 0x284) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x284) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x284) (U256.toNat 0x364) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x284) (U256.toNat 0x344) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x284) (U256.toNat 0x324) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x284) (U256.toNat 0x304) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x284) (U256.toNat 0x2e4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x284) (U256.toNat 0x2c4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x284) (U256.toNat 0x2a4) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x284) _

theorem tm34_w2a4 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x2a4) = (U256.signextend 0x2 (U256.signextend 0x2
      (U256.signextend 0x2 (v.k1 >>> U256.toNat 0xb8)))) :=
  (wordAt_mstore_ne _ (U256.toNat 0x2a4) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2a4) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2a4) (U256.toNat 0x364) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2a4) (U256.toNat 0x344) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2a4) (U256.toNat 0x324) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2a4) (U256.toNat 0x304) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2a4) (U256.toNat 0x2e4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2a4) (U256.toNat 0x2c4) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x2a4) _

theorem tm34_w2c4 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x2c4) = (U256.and (U256.and
      0xffffffffffffffffffffffffffffffffffffffff (U256.and
      0xffffffffffffffffffffffffffffffffffffffff v.k2)) 0xffffffffffffffffffffffffffffffffffffffff)
      :=
  (wordAt_mstore_ne _ (U256.toNat 0x2c4) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2c4) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2c4) (U256.toNat 0x364) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2c4) (U256.toNat 0x344) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2c4) (U256.toNat 0x324) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2c4) (U256.toNat 0x304) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2c4) (U256.toNat 0x2e4) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x2c4) _

theorem tm34_w2e4 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x2e4) = (U256.signextend 0x2 (U256.signextend 0x2 (v.info >>>
      U256.toNat 0x8))) :=
  (wordAt_mstore_ne _ (U256.toNat 0x2e4) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2e4) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2e4) (U256.toNat 0x364) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2e4) (U256.toNat 0x344) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2e4) (U256.toNat 0x324) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x2e4) (U256.toNat 0x304) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x2e4) _

theorem tm34_w304 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x304) = (U256.signextend 0x2 (U256.signextend 0x2 (v.info >>>
      U256.toNat 0x20))) :=
  (wordAt_mstore_ne _ (U256.toNat 0x304) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x304) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x304) (U256.toNat 0x364) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x304) (U256.toNat 0x344) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x304) (U256.toNat 0x324) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x304) _

theorem tm34_w324 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x324) = (0x0 - v.x) :=
  (wordAt_mstore_ne _ (U256.toNat 0x324) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x324) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x324) (U256.toNat 0x364) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x324) (U256.toNat 0x344) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x324) _

theorem tm34_w344 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x344) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x344) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x344) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x344) (U256.toNat 0x364) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x344) _

theorem tm34_w364 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x364) = 0x140 :=
  (wordAt_mstore_ne _ (U256.toNat 0x364) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x364) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x364) _

theorem tm34_w384 (m0 : Memory) (v : Vals) :
    (tm34 m0 v).wordAt (U256.toNat 0x384) = 0x0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x384) (U256.toNat 0x3a4) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x384) _

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
