import Blanc.Lift.UniswapV4.PositionManager.GasCallbackKit

/-!
# The position manager's `unsubscribe(uint256)`: what its walk reads

The vocabulary of the gas walk of the deployed position manager's `unsubscribe(uint256)`
(selector `0xad0b27fb`), entered as a frame of its own or as a self-`DELEGATECALL` of
`multicall(bytes[])`: the words the path does not fix, what it reads of the frame and of the
world, the tests it makes, and the memory it builds.

* `Vals`: the words that are variables along the path. `t` is the token (call data offset `4`),
  `cw` the caller's word; `ow`, `apw`, `opw` are `_ownerOf[t]`, `getApproved[t]` and
  `isApprovedForAll[owner][caller]`; `sw` is `_subscriber[t]` and `info` `positionInfo[t]`, as
  read before the first `SSTORE`; `sw2` is `_subscriber[t]` read again after it; `unl` is the word
  the PoolManager's `exttload` returns for the lock slot.
* `Req`, `Reads`, `Reads1`, `Facts`, `IsHolder`, `IsApproved`, `IsOperator`: the frame, the world
  before and after the first `SSTORE`, and the comparisons that select the path.
* The memory versions (`um` before the PoolManager query, `qm`/`am`/`om` before the approval
  check ends, `tm` after it, over whatever memory `m0` the check left).

The definitions and lemmas from the first memory version on were written by a script from an
independent Python trace of the bytes; the kernel checks each.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie managerWord)
open Blanc.Lift.UniswapV4.PositionManager.GasCallback (scratch_hash)

/-! ### The words the path does not fix -/

/-- The words that are variables along the walk. -/
structure Vals where
  /-- The token id (call data offset `4`). -/
  t : U256
  /-- The caller's word (`CALLER` at pc `0x1c69`). -/
  cw : U256
  /-- `_ownerOf[t]` (`SLOAD` at pc `0x265c`). -/
  ow : U256
  /-- `getApproved[t]` (`SLOAD` at pc `0x3342`). -/
  apw : U256
  /-- `isApprovedForAll[owner][caller]` (`SLOAD` at pc `0x3326`). -/
  opw : U256
  /-- `_subscriber[t]` (`SLOAD` at pc `0xb3c`). -/
  sw : U256
  /-- `positionInfo[t]` (`SLOAD` at pc `0x3192`). -/
  info : U256
  /-- `_subscriber[t]` read again after the first `SSTORE` (`SLOAD` at pc `0xc58`). -/
  sw2 : U256
  /-- The PoolManager's lock word, returned by `exttload` (written at `0x80`). -/
  unl : U256

/-- The slot of `isApprovedForAll[owner]`: the owner hashed with base slot `5` (pc `0x330f`). -/
def Vals.opInner (v : Vals) : U256 :=
  keccakTwoWords (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) 0x5

/-- The subscriber's word as the path carries it on the stack. -/
def Vals.subWord (v : Vals) : U256 :=
  U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff

/-! ### What the walk reads of the frame and the world, and the tests it makes -/

/-- **What the walk reads of the frame**: the certified code, a covered fork, 36 bytes of call
data whose word at `4` is the token, and the caller's word. -/
structure Req (ctx : CallContext) (v : Vals) : Prop where
  code : ctx.code = code
  fork : WalkRules ctx.block.fork
  sizeWord : ctx.calldata.length.toU256 = 0x24
  callerWord : ctx.caller.toU256 = v.cw
  w4 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x4) 32 0) = v.t

/-- **What the walk reads of the world before it writes**: the recipient's storage words at the
slots the bytecode hashes, each named by a field of `v`. -/
structure Reads (W : World) (ctx : CallContext) (v : Vals) : Prop where
  owner : (Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords v.t 0x2) = v.ow
  approved : (Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords v.t 0x4) = v.apw
  operator : (Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.cw) v.opInner) = v.opw
  sub : (Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords v.t 0x7) = v.sw
  info : (Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords v.t 0x9) = v.info

/-- **What the walk reads after the first `SSTORE`**: the subscriber slot again. -/
structure Reads1 (W : World) (ctx : CallContext) (v : Vals) : Prop where
  sub2 : (Jaune.State.get W.state ctx.recipient).storage.get (keccakTwoWords v.t 0x7) = v.sw2

/-- **The tests every path makes**: the PoolManager is locked (pc `0x300c`), the token has an
owner (pc `0x2663`), and it has a subscriber (pc `0x317f`). -/
structure Facts (v : Vals) : Prop where
  locked : U256.eqCheck v.unl 0 = 0x1
  ownerNZ : U256.eqCheck (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0 = 0x0
  subNZ : U256.eqCheck (U256.and (U256.and 0xffffffffffffffffffffffffffffffffffffffff v.sw) 0xffffffffffffffffffffffffffffffffffffffff) 0 = 0x0

/-- The caller is the token's owner (the comparison at pc `0x32d6` holds). -/
structure IsHolder (v : Vals) : Prop where
  own : U256.eqCheck (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff) (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) = 0x1

/-- The caller is not the owner and is the address approved for the token (pc `0x3344`). -/
structure IsApproved (v : Vals) : Prop where
  own : U256.eqCheck (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff) (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) = 0x0
  app : U256.eqCheck (U256.and v.apw 0xffffffffffffffffffffffffffffffffffffffff) (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff) = 0x1

/-- The caller is neither the owner nor the approved address, and is an operator of the owner
(the flag read at pc `0x3326`, tested at `0x1c6f`). -/
structure IsOperator (v : Vals) : Prop where
  own : U256.eqCheck (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff) (U256.and (U256.and v.ow 0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) = 0x0
  app : U256.eqCheck (U256.and v.apw 0xffffffffffffffffffffffffffffffffffffffff) (U256.and v.cw 0xffffffffffffffffffffffffffffffffffffffff) = 0x0
  opr : U256.eqCheck (U256.and v.opw 0xff) 0 = 0x0

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World} {v : Vals}

/-! ### The base memory -/

theorem mem0_size : GasEntry.mem0.size = 96 := by decide +kernel

theorem mem0_w40 : GasEntry.mem0.wordAt (U256.toNat 0x40) = 0x80 := by decide +kernel

/-! ### The jump destinations of the path -/

theorem jd1f5 : jumpdestOk code (0x1f5 : U256).toNat = true := by decide +kernel

theorem jd2b5 : jumpdestOk code (0x2b5 : U256).toNat = true := by decide +kernel

theorem jd50e : jumpdestOk code (0x50e : U256).toNat = true := by decide +kernel

theorem jd656 : jumpdestOk code (0x656 : U256).toNat = true := by decide +kernel

theorem jd6ae : jumpdestOk code (0x6ae : U256).toNat = true := by decide +kernel

theorem jdb3b : jumpdestOk code (0xb3b : U256).toNat = true := by decide +kernel

theorem jdc56 : jumpdestOk code (0xc56 : U256).toNat = true := by decide +kernel

theorem jd1c28 : jumpdestOk code (0x1c28 : U256).toNat = true := by decide +kernel

theorem jd1c60 : jumpdestOk code (0x1c60 : U256).toNat = true := by decide +kernel

theorem jd1c6e : jumpdestOk code (0x1c6e : U256).toNat = true := by decide +kernel

theorem jd25e3 : jumpdestOk code (0x25e3 : U256).toNat = true := by decide +kernel

theorem jd2648 : jumpdestOk code (0x2648 : U256).toNat = true := by decide +kernel

theorem jd2f7a : jumpdestOk code (0x2f7a : U256).toNat = true := by decide +kernel

theorem jd2f8d : jumpdestOk code (0x2f8d : U256).toNat = true := by decide +kernel

theorem jd2f9c : jumpdestOk code (0x2f9c : U256).toNat = true := by decide +kernel

theorem jd300a : jumpdestOk code (0x300a : U256).toNat = true := by decide +kernel

theorem jd3029 : jumpdestOk code (0x3029 : U256).toNat = true := by decide +kernel

theorem jd315e : jumpdestOk code (0x315e : U256).toNat = true := by decide +kernel

theorem jd317b : jumpdestOk code (0x317b : U256).toNat = true := by decide +kernel

theorem jd31cb : jumpdestOk code (0x31cb : U256).toNat = true := by decide +kernel

theorem jd31d2 : jumpdestOk code (0x31d2 : U256).toNat = true := by decide +kernel

theorem jd3267 : jumpdestOk code (0x3267 : U256).toNat = true := by decide +kernel

theorem jd326f : jumpdestOk code (0x326f : U256).toNat = true := by decide +kernel

theorem jd3275 : jumpdestOk code (0x3275 : U256).toNat = true := by decide +kernel

theorem jd3283 : jumpdestOk code (0x3283 : U256).toNat = true := by decide +kernel

theorem jd32b6 : jumpdestOk code (0x32b6 : U256).toNat = true := by decide +kernel

theorem jd32c7 : jumpdestOk code (0x32c7 : U256).toNat = true := by decide +kernel

theorem jd32de : jumpdestOk code (0x32de : U256).toNat = true := by decide +kernel

theorem jd32ea : jumpdestOk code (0x32ea : U256).toNat = true := by decide +kernel

theorem jd3303 : jumpdestOk code (0x3303 : U256).toNat = true := by decide +kernel

theorem jd3325 : jumpdestOk code (0x3325 : U256).toNat = true := by decide +kernel

theorem jd332a : jumpdestOk code (0x332a : U256).toNat = true := by decide +kernel

/-! ### The memory of the path -/

/-- The memory after step 40 (pc `0x2fd3`):
  `0xf135baaa00000000000000000000000000000000000000000000000000000000` written at `0x80`. -/
def um1 : Memory :=
  GasEntry.mem0.write (U256.toNat 0x80) (U256.toBytes
    0xf135baaa00000000000000000000000000000000000000000000000000000000)

theorem um1_size : um1.size = 160 :=
  (size_mstore mem0_size (by decide) (U256.toNat 0x80)
    0xf135baaa00000000000000000000000000000000000000000000000000000000).trans (by decide +kernel)

/-- The memory after step 45 (pc `0x2ff9`):
  `0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23` written at `0x84`. -/
def um2 : Memory :=
  um1.write (U256.toNat 0x84) (U256.toBytes
    0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23)

theorem um2_size : um2.size = 192 :=
  (size_mstore um1_size (by decide) (U256.toNat 0x84)
    0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23).trans (by decide +kernel)

/-- The memory after step 92 (pc `0x6ed`): `0xa0` written at `0x40`. -/
def qm1 (m0 : Memory) : Memory :=
  m0.write (U256.toNat 0x40) (U256.toBytes 0xa0)

theorem qm1_size (m0 : Memory) (h0 : m0.size = 192) : (qm1 m0).size = 192 :=
  (size_mstore h0 (by decide) (U256.toNat 0x40) 0xa0).trans (by decide +kernel)

/-- The memory after step 142 (pc `0x264a`): `v.t` written at `0x0`. -/
def qm2 (m0 : Memory) (v : Vals) : Memory :=
  (qm1 m0).write (U256.toNat 0x0) (U256.toBytes v.t)

theorem qm2_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (qm2 m0 v).size = 192 :=
  (size_mstore (qm1_size m0 h0) (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 145 (pc `0x264f`): `0x2` written at `0x20`. -/
def qm3 (m0 : Memory) (v : Vals) : Memory :=
  (qm2 m0 v).write (U256.toNat 0x20) (U256.toBytes 0x2)

theorem qm3_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (qm3 m0 v).size = 192 :=
  (size_mstore (qm2_size m0 v h0) (by decide) (U256.toNat 0x20) 0x2).trans (by decide +kernel)

/-- The memory after step 194 (pc `0x3330`): `v.t` written at `0x0`. -/
def am4 (m0 : Memory) (v : Vals) : Memory :=
  (qm3 m0 v).write (U256.toNat 0x0) (U256.toBytes v.t)

theorem am4_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (am4 m0 v).size = 192 :=
  (size_mstore (qm3_size m0 v h0) (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 197 (pc `0x3335`): `0x4` written at `0x20`. -/
def am5 (m0 : Memory) (v : Vals) : Memory :=
  (am4 m0 v).write (U256.toNat 0x20) (U256.toBytes 0x4)

theorem am5_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (am5 m0 v).size = 192 :=
  (size_mstore (am4_size m0 v h0) (by decide) (U256.toNat 0x20) 0x4).trans (by decide +kernel)

/-- The memory after step 194 (pc `0x3330`): `v.t` written at `0x0`. -/
def om4 (m0 : Memory) (v : Vals) : Memory :=
  (qm3 m0 v).write (U256.toNat 0x0) (U256.toBytes v.t)

theorem om4_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (om4 m0 v).size = 192 :=
  (size_mstore (qm3_size m0 v h0) (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 197 (pc `0x3335`): `0x4` written at `0x20`. -/
def om5 (m0 : Memory) (v : Vals) : Memory :=
  (om4 m0 v).write (U256.toNat 0x20) (U256.toBytes 0x4)

theorem om5_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (om5 m0 v).size = 192 :=
  (size_mstore (om4_size m0 v h0) (by decide) (U256.toNat 0x20) 0x4).trans (by decide +kernel)

/-- The memory after step 236 (pc `0x264a`): `v.t` written at `0x0`. -/
def om6 (m0 : Memory) (v : Vals) : Memory :=
  (om5 m0 v).write (U256.toNat 0x0) (U256.toBytes v.t)

theorem om6_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (om6 m0 v).size = 192 :=
  (size_mstore (om5_size m0 v h0) (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 239 (pc `0x264f`): `0x2` written at `0x20`. -/
def om7 (m0 : Memory) (v : Vals) : Memory :=
  (om6 m0 v).write (U256.toNat 0x20) (U256.toBytes 0x2)

theorem om7_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (om7 m0 v).size = 192 :=
  (size_mstore (om6_size m0 v h0) (by decide) (U256.toNat 0x20) 0x2).trans (by decide +kernel)

/-- The memory after step 267 (pc `0x3306`): `(U256.and (U256.and v.ow
  0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff)` written
  at `0x0`. -/
def om8 (m0 : Memory) (v : Vals) : Memory :=
  (om7 m0 v).write (U256.toNat 0x0) (U256.toBytes (U256.and (U256.and v.ow
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff))

theorem om8_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (om8 m0 v).size = 192 :=
  (size_mstore (om7_size m0 v h0) (by decide) (U256.toNat 0x0) (U256.and (U256.and v.ow
    0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff)).trans
    (by decide +kernel)

/-- The memory after step 270 (pc `0x330b`): `0x5` written at `0x20`. -/
def om9 (m0 : Memory) (v : Vals) : Memory :=
  (om8 m0 v).write (U256.toNat 0x20) (U256.toBytes 0x5)

theorem om9_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (om9 m0 v).size = 192 :=
  (size_mstore (om8_size m0 v h0) (by decide) (U256.toNat 0x20) 0x5).trans (by decide +kernel)

/-- The memory after step 282 (pc `0x331b`): `(U256.and 0xffffffffffffffffffffffffffffffffffffffff
  v.cw)` written at `0x0`. -/
def om10 (m0 : Memory) (v : Vals) : Memory :=
  (om9 m0 v).write (U256.toNat 0x0) (U256.toBytes (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.cw))

theorem om10_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (om10 m0 v).size = 192 :=
  (size_mstore (om9_size m0 v h0) (by decide) (U256.toNat 0x0) (U256.and
    0xffffffffffffffffffffffffffffffffffffffff v.cw)).trans (by decide +kernel)

/-- The memory after step 284 (pc `0x331e`): `v.opInner` written at `0x20`. -/
def om11 (m0 : Memory) (v : Vals) : Memory :=
  (om10 m0 v).write (U256.toNat 0x20) (U256.toBytes v.opInner)

theorem om11_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (om11 m0 v).size = 192 :=
  (size_mstore (om10_size m0 v h0) (by decide) (U256.toNat 0x20) v.opInner).trans
    (by decide +kernel)

/-- The memory after step 216 (pc `0x316f`): `v.t` written at `0x0`. -/
def tm1 (m0 : Memory) (v : Vals) : Memory :=
  m0.write (U256.toNat 0x0) (U256.toBytes v.t)

theorem tm1_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (tm1 m0 v).size = 192 :=
  (size_mstore h0 (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 219 (pc `0x3174`): `0x7` written at `0x20`. -/
def tm2 (m0 : Memory) (v : Vals) : Memory :=
  (tm1 m0 v).write (U256.toNat 0x20) (U256.toBytes 0x7)

theorem tm2_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (tm2 m0 v).size = 192 :=
  (size_mstore (tm1_size m0 v h0) (by decide) (U256.toNat 0x20) 0x7).trans (by decide +kernel)

/-- The memory after step 245 (pc `0x3187`): `v.t` written at `0x0`. -/
def tm3 (m0 : Memory) (v : Vals) : Memory :=
  (tm2 m0 v).write (U256.toNat 0x0) (U256.toBytes v.t)

theorem tm3_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (tm3 m0 v).size = 192 :=
  (size_mstore (tm2_size m0 v h0) (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 248 (pc `0x318c`): `0x9` written at `0x20`. -/
def tm4 (m0 : Memory) (v : Vals) : Memory :=
  (tm3 m0 v).write (U256.toNat 0x20) (U256.toBytes 0x9)

theorem tm4_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (tm4 m0 v).size = 192 :=
  (size_mstore (tm3_size m0 v h0) (by decide) (U256.toNat 0x20) 0x9).trans (by decide +kernel)

/-- The memory after step 262 (pc `0x31bf`): `v.t` written at `0x0`. -/
def tm5 (m0 : Memory) (v : Vals) : Memory :=
  (tm4 m0 v).write (U256.toNat 0x0) (U256.toBytes v.t)

theorem tm5_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (tm5 m0 v).size = 192 :=
  (size_mstore (tm4_size m0 v h0) (by decide) (U256.toNat 0x0) v.t).trans (by decide +kernel)

/-- The memory after step 265 (pc `0x31c4`): `0x7` written at `0x20`. -/
def tm6 (m0 : Memory) (v : Vals) : Memory :=
  (tm5 m0 v).write (U256.toNat 0x20) (U256.toBytes 0x7)

theorem tm6_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (tm6 m0 v).size = 192 :=
  (size_mstore (tm5_size m0 v h0) (by decide) (U256.toNat 0x20) 0x7).trans (by decide +kernel)

/-- The memory after step 304 (pc `0x3251`):
  `0xaf45dd1400000000000000000000000000000000000000000000000000000000` written at `0xa0`. -/
def tm7 (m0 : Memory) (v : Vals) : Memory :=
  (tm6 m0 v).write (U256.toNat 0xa0) (U256.toBytes
    0xaf45dd1400000000000000000000000000000000000000000000000000000000)

theorem tm7_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (tm7 m0 v).size = 192 :=
  (size_mstore (tm6_size m0 v h0) (by decide) (U256.toNat 0xa0)
    0xaf45dd1400000000000000000000000000000000000000000000000000000000).trans (by decide +kernel)

/-- The memory after step 320 (pc `0x3265`): `v.t` written at `0xa4`. -/
def tm8 (m0 : Memory) (v : Vals) : Memory :=
  (tm7 m0 v).write (U256.toNat 0xa4) (U256.toBytes v.t)

theorem tm8_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (tm8 m0 v).size = 224 :=
  (size_mstore (tm7_size m0 v h0) (by decide) (U256.toNat 0xa4) v.t).trans (by decide +kernel)

/-- The memory after step 355 (pc `0x6ed`): `0xa0` written at `0x40`. -/
def tm9 (m0 : Memory) (v : Vals) : Memory :=
  (tm8 m0 v).write (U256.toNat 0x40) (U256.toBytes 0xa0)

theorem tm9_size (m0 : Memory) (v : Vals) (h0 : m0.size = 192) : (tm9 m0 v).size = 224 :=
  (size_mstore (tm8_size m0 v h0) (by decide) (U256.toNat 0x40) 0xa0).trans (by decide +kernel)

theorem qm1_w80 (m0 : Memory) (hret : m0.wordAt (U256.toNat 0x80) = v.unl) :
    (qm1 m0).wordAt (U256.toNat 0x80) = v.unl :=
  (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x40) _ (by decide +kernel)).trans <|
    hret

theorem qm3_w0 (m0 : Memory) (v : Vals) :
    (qm3 m0 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem qm3_w20 (m0 : Memory) (v : Vals) :
    (qm3 m0 v).wordAt (U256.toNat 0x20) = 0x2 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem am5_w0 (m0 : Memory) (v : Vals) :
    (am5 m0 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem am5_w20 (m0 : Memory) (v : Vals) :
    (am5 m0 v).wordAt (U256.toNat 0x20) = 0x4 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem om5_w0 (m0 : Memory) (v : Vals) :
    (om5 m0 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem om5_w20 (m0 : Memory) (v : Vals) :
    (om5 m0 v).wordAt (U256.toNat 0x20) = 0x4 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem om7_w0 (m0 : Memory) (v : Vals) :
    (om7 m0 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem om7_w20 (m0 : Memory) (v : Vals) :
    (om7 m0 v).wordAt (U256.toNat 0x20) = 0x2 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem om9_w0 (m0 : Memory) (v : Vals) :
    (om9 m0 v).wordAt (U256.toNat 0x0) = (U256.and (U256.and v.ow
      0xffffffffffffffffffffffffffffffffffffffff) 0xffffffffffffffffffffffffffffffffffffffff) :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem om9_w20 (m0 : Memory) (v : Vals) :
    (om9 m0 v).wordAt (U256.toNat 0x20) = 0x5 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem om11_w0 (m0 : Memory) (v : Vals) :
    (om11 m0 v).wordAt (U256.toNat 0x0) = (U256.and 0xffffffffffffffffffffffffffffffffffffffff
      v.cw) :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem om11_w20 (m0 : Memory) (v : Vals) :
    (om11 m0 v).wordAt (U256.toNat 0x20) = v.opInner :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem tm2_w0 (m0 : Memory) (v : Vals) :
    (tm2 m0 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem tm2_w20 (m0 : Memory) (v : Vals) :
    (tm2 m0 v).wordAt (U256.toNat 0x20) = 0x7 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem tm4_w0 (m0 : Memory) (v : Vals) :
    (tm4 m0 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem tm4_w20 (m0 : Memory) (v : Vals) :
    (tm4 m0 v).wordAt (U256.toNat 0x20) = 0x9 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem tm4_w40 (m0 : Memory) (v : Vals) (hfp : m0.wordAt (U256.toNat 0x40) = 0xa0) :
    (tm4 m0 v).wordAt (U256.toNat 0x40) = 0xa0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    hfp

theorem tm6_w0 (m0 : Memory) (v : Vals) :
    (tm6 m0 v).wordAt (U256.toNat 0x0) = v.t :=
  (wordAt_mstore_ne _ (U256.toNat 0x0) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x0) _

theorem tm6_w20 (m0 : Memory) (v : Vals) :
    (tm6 m0 v).wordAt (U256.toNat 0x20) = 0x7 :=
  wordAt_mstore _ (U256.toNat 0x20) _

theorem tm6_w40 (m0 : Memory) (v : Vals) (hfp : m0.wordAt (U256.toNat 0x40) = 0xa0) :
    (tm6 m0 v).wordAt (U256.toNat 0x40) = 0xa0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x20) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x0) _ (by decide +kernel)).trans <|
    (tm4_w40 m0 v hfp)

end Blanc.Lift.UniswapV4.PositionManager.GasUnsubscribe
