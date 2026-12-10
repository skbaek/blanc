import Blanc.Lift.UniswapV4.PositionManager.GasToCall

/-!
# The position manager's `multicall(bytes[])` for a two-call bundle: what its walk reads

The vocabulary of the gas walk of the deployed position manager's `multicall(bytes[])`
(selector `0xac9650d8`) entered with the bundle of two calls the withdrawal of a subscribed
position sends: `unsubscribe(t)` (36 bytes) and `modifyLiquidities(unlockData, deadline)` (676
bytes). Along that path every word the frame computes is a constant: the call data's offsets
and lengths, the frame's own address, and the gas word each `DELEGATECALL` forwards; the two
elements' bytes enter memory only as copies, never as stack words.

* `MReq`: what the walk reads of the frame (the certified code, a covered fork, `964` bytes of
  call data whose head words are the bundle's offsets and lengths, its own address).
* `size_cdcopy`: the size of memory after a call-data copy.
* The memory versions `mc1` to `mc19` (from the second copy on they hold call-data bytes, so
  they take the call data `cd`), their sizes and the words the walk reads back.

The definitions and lemmas from the first memory version on were written by a script from an
independent Python trace of the bytes; the kernel checks each.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasMulticall

open Jaune Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.GasToCall (nextAt_trie jumpAt_trie)

/-- The position manager's address as a word. -/
def posmWord : U256 := 0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e

/-- **What the walk reads of the frame**: the certified code, a covered fork, `964` bytes of call
data whose head words are the two-element `bytes[]` bundle's (selector, offset `0x20`, length
`2`, element offsets `0x40` and `0xa0`, element lengths `0x24` and `0x2a4`), and the frame's own
address, the position manager's. -/
structure MReq (ctx : CallContext) : Prop where
  code : ctx.code = code
  fork : WalkRules ctx.block.fork
  sizeWord : ctx.calldata.length.toU256 = 0x3c4
  selfWord : ctx.recipient.toU256 = 0xbd216513d74c8cf14cf4747e6aaa6420ff64ee9e
  w0 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x0) 32 0) =
    0xac9650d800000000000000000000000000000000000000000000000000000000
  w4 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x4) 32 0) = 0x20
  w24 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x24) 32 0) = 0x2
  w44 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x44) 32 0) = 0x40
  w64 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x64) 32 0) = 0xa0
  w84 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x84) 32 0) = 0x24
  we4 : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0xe4) 32 0) = 0x2a4

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- A call-data copy into word-aligned memory extends it as the extension rule says. -/
theorem size_cdcopy {m : Memory} {n : Nat} (hm : m.size = n) (hal : 32 ∣ n) (i o l : Nat)
    (cd : Bytes) : (m.write i (cd.sliceD o l 0)).size = memorySizeAfterAccess n i l := by
  rw [MemoryEffect.write_size (hm ▸ hal), hm, sliceD_length]

theorem mcE_size : Memory.empty.size = 0 := rfl

/-! ### The jump destinations of the path -/

theorem jd22 : jumpdestOk code (0x22 : U256).toNat = true := by decide +kernel

theorem jd1fa : jumpdestOk code (0x1fa : U256).toNat = true := by decide +kernel

theorem jd2e5 : jumpdestOk code (0x2e5 : U256).toNat = true := by decide +kernel

theorem jd4f3 : jumpdestOk code (0x4f3 : U256).toNat = true := by decide +kernel

theorem jd6ae : jumpdestOk code (0x6ae : U256).toNat = true := by decide +kernel

theorem jd14a6 : jumpdestOk code (0x14a6 : U256).toNat = true := by decide +kernel

theorem jd1aae : jumpdestOk code (0x1aae : U256).toNat = true := by decide +kernel

theorem jd1ad1 : jumpdestOk code (0x1ad1 : U256).toNat = true := by decide +kernel

theorem jd1ae0 : jumpdestOk code (0x1ae0 : U256).toNat = true := by decide +kernel

theorem jd1b1c : jumpdestOk code (0x1b1c : U256).toNat = true := by decide +kernel

theorem jd1b2b : jumpdestOk code (0x1b2b : U256).toNat = true := by decide +kernel

theorem jd1b57 : jumpdestOk code (0x1b57 : U256).toNat = true := by decide +kernel

theorem jd1b61 : jumpdestOk code (0x1b61 : U256).toNat = true := by decide +kernel

theorem jd1b6f : jumpdestOk code (0x1b6f : U256).toNat = true := by decide +kernel

theorem jd1b9c : jumpdestOk code (0x1b9c : U256).toNat = true := by decide +kernel

theorem jd1b9f : jumpdestOk code (0x1b9f : U256).toNat = true := by decide +kernel

theorem jd1baa : jumpdestOk code (0x1baa : U256).toNat = true := by decide +kernel

theorem jd1bbf : jumpdestOk code (0x1bbf : U256).toNat = true := by decide +kernel

theorem jd1bcc : jumpdestOk code (0x1bcc : U256).toNat = true := by decide +kernel

theorem jd1bdc : jumpdestOk code (0x1bdc : U256).toNat = true := by decide +kernel

theorem jd1be9 : jumpdestOk code (0x1be9 : U256).toNat = true := by decide +kernel

theorem jd1bfd : jumpdestOk code (0x1bfd : U256).toNat = true := by decide +kernel

theorem jd1c08 : jumpdestOk code (0x1c08 : U256).toNat = true := by decide +kernel

theorem jd1c17 : jumpdestOk code (0x1c17 : U256).toNat = true := by decide +kernel

theorem jd2490 : jumpdestOk code (0x2490 : U256).toNat = true := by decide +kernel

theorem jd2747 : jumpdestOk code (0x2747 : U256).toNat = true := by decide +kernel

theorem jd278c : jumpdestOk code (0x278c : U256).toNat = true := by decide +kernel

theorem jd27f1 : jumpdestOk code (0x27f1 : U256).toNat = true := by decide +kernel

theorem jd27fe : jumpdestOk code (0x27fe : U256).toNat = true := by decide +kernel

/-! ### The memory of the path -/

/-- The memory after step 2 (pc `0x4`): `0x80` written at `0x40`. -/
def mc1 : Memory :=
  Memory.empty.write (U256.toNat 0x40) (U256.toBytes 0x80)

theorem mc1_size : mc1.size = 96 :=
  (size_mstore mcE_size (by decide) (U256.toNat 0x40) 0x80).trans
    (by decide +kernel)

/-- The memory after step 274 (pc `0x6ed`): `0xe0` written at `0x40`. -/
def mc2 : Memory :=
  mc1.write (U256.toNat 0x40) (U256.toBytes 0xe0)

theorem mc2_size : mc2.size = 96 :=
  (size_mstore mc1_size (by decide) (U256.toNat 0x40) 0xe0).trans
    (by decide +kernel)

/-- The memory after step 279 (pc `0x1b72`): `0x2` written at `0x80`. -/
def mc3 : Memory :=
  mc2.write (U256.toNat 0x80) (U256.toBytes 0x2)

theorem mc3_size : mc3.size = 160 :=
  (size_mstore mc2_size (by decide) (U256.toNat 0x80) 0x2).trans
    (by decide +kernel)

/-- The memory after step 315 (pc `0x1c22`): `0x60` written at `0xa0`. -/
def mc4 : Memory :=
  mc3.write (U256.toNat 0xa0) (U256.toBytes 0x60)

theorem mc4_size : mc4.size = 192 :=
  (size_mstore mc3_size (by decide) (U256.toNat 0xa0) 0x60).trans
    (by decide +kernel)

/-- The memory after step 334 (pc `0x1c22`): `0x60` written at `0xc0`. -/
def mc5 : Memory :=
  mc4.write (U256.toNat 0xc0) (U256.toBytes 0x60)

theorem mc5_size : mc5.size = 224 :=
  (size_mstore mc4_size (by decide) (U256.toNat 0xc0) 0x60).trans
    (by decide +kernel)

/-- The memory after step 425 (pc `0x27f7`): the call data's `0x24` bytes at `0xa4` copied to `0xe0`. -/
def mc6 (cd : Bytes) : Memory :=
  mc5.write (U256.toNat 0xe0) (cd.sliceD (U256.toNat 0xa4) (U256.toNat 0x24) 0)

theorem mc6_size (cd : Bytes) : (mc6 cd).size = 288 :=
  (size_cdcopy mc5_size (by decide) _ _ _ cd).trans (by decide +kernel)

/-- The memory after step 429 (pc `0x27fb`): `0x0` written at `0x104`. -/
def mc7 (cd : Bytes) : Memory :=
  (mc6 cd).write (U256.toNat 0x104) (U256.toBytes 0x0)

theorem mc7_size (cd : Bytes) : (mc7 cd).size = 320 :=
  (size_mstore (mc6_size cd) (by decide) (U256.toNat 0x104) 0x0).trans
    (by decide +kernel)

/-- The memory after step 480 (pc `0x1bfe`): `0x60` written at `0xa0`. -/
def mc8 (cd : Bytes) : Memory :=
  (mc7 cd).write (U256.toNat 0xa0) (U256.toBytes 0x60)

theorem mc8_size (cd : Bytes) : (mc8 cd).size = 320 :=
  (size_mstore (mc7_size cd) (by decide) (U256.toNat 0xa0) 0x60).trans
    (by decide +kernel)

/-- The memory after step 585 (pc `0x27f7`): the call data's `0x2a4` bytes at `0x104` copied to `0xe0`. -/
def mc9 (cd : Bytes) : Memory :=
  (mc8 cd).write (U256.toNat 0xe0) (cd.sliceD (U256.toNat 0x104) (U256.toNat 0x2a4) 0)

theorem mc9_size (cd : Bytes) : (mc9 cd).size = 928 :=
  (size_cdcopy (mc8_size cd) (by decide) _ _ _ cd).trans (by decide +kernel)

/-- The memory after step 589 (pc `0x27fb`): `0x0` written at `0x384`. -/
def mc10 (cd : Bytes) : Memory :=
  (mc9 cd).write (U256.toNat 0x384) (U256.toBytes 0x0)

theorem mc10_size (cd : Bytes) : (mc10 cd).size = 960 :=
  (size_mstore (mc9_size cd) (by decide) (U256.toNat 0x384) 0x0).trans
    (by decide +kernel)

/-- The memory after step 640 (pc `0x1bfe`): `0x60` written at `0xc0`. -/
def mc11 (cd : Bytes) : Memory :=
  (mc10 cd).write (U256.toNat 0xc0) (U256.toBytes 0x60)

theorem mc11_size (cd : Bytes) : (mc11 cd).size = 960 :=
  (size_mstore (mc10_size cd) (by decide) (U256.toNat 0xc0) 0x60).trans
    (by decide +kernel)

/-- The memory after step 687 (pc `0x1ab6`): `0x20` written at `0xe0`. -/
def mc12 (cd : Bytes) : Memory :=
  (mc11 cd).write (U256.toNat 0xe0) (U256.toBytes 0x20)

theorem mc12_size (cd : Bytes) : (mc12 cd).size = 960 :=
  (size_mstore (mc11_size cd) (by decide) (U256.toNat 0xe0) 0x20).trans
    (by decide +kernel)

/-- The memory after step 692 (pc `0x1abb`): `0x2` written at `0x100`. -/
def mc13 (cd : Bytes) : Memory :=
  (mc12 cd).write (U256.toNat 0x100) (U256.toBytes 0x2)

theorem mc13_size (cd : Bytes) : (mc13 cd).size = 960 :=
  (size_mstore (mc12_size cd) (by decide) (U256.toNat 0x100) 0x2).trans
    (by decide +kernel)

/-- The memory after step 733 (pc `0x1b15`): `0x40` written at `0x120`. -/
def mc14 (cd : Bytes) : Memory :=
  (mc13 cd).write (U256.toNat 0x120) (U256.toBytes 0x40)

theorem mc14_size (cd : Bytes) : (mc14 cd).size = 960 :=
  (size_mstore (mc13_size cd) (by decide) (U256.toNat 0x120) 0x40).trans
    (by decide +kernel)

/-- The memory after step 752 (pc `0x315`): `0x0` written at `0x160`. -/
def mc15 (cd : Bytes) : Memory :=
  (mc14 cd).write (U256.toNat 0x160) (U256.toBytes 0x0)

theorem mc15_size (cd : Bytes) : (mc15 cd).size = 960 :=
  (size_mstore (mc14_size cd) (by decide) (U256.toNat 0x160) 0x0).trans
    (by decide +kernel)

/-- The memory after step 764 (pc `0x321`): `0x0` written at `0x180`. -/
def mc16 (cd : Bytes) : Memory :=
  (mc15 cd).write (U256.toNat 0x180) (U256.toBytes 0x0)

theorem mc16_size (cd : Bytes) : (mc16 cd).size = 960 :=
  (size_mstore (mc15_size cd) (by decide) (U256.toNat 0x180) 0x0).trans
    (by decide +kernel)

/-- The memory after step 807 (pc `0x1b15`): `0x60` written at `0x140`. -/
def mc17 (cd : Bytes) : Memory :=
  (mc16 cd).write (U256.toNat 0x140) (U256.toBytes 0x60)

theorem mc17_size (cd : Bytes) : (mc17 cd).size = 960 :=
  (size_mstore (mc16_size cd) (by decide) (U256.toNat 0x140) 0x60).trans
    (by decide +kernel)

/-- The memory after step 826 (pc `0x315`): `0x0` written at `0x180`. -/
def mc18 (cd : Bytes) : Memory :=
  (mc17 cd).write (U256.toNat 0x180) (U256.toBytes 0x0)

theorem mc18_size (cd : Bytes) : (mc18 cd).size = 960 :=
  (size_mstore (mc17_size cd) (by decide) (U256.toNat 0x180) 0x0).trans
    (by decide +kernel)

/-- The memory after step 838 (pc `0x321`): `0x0` written at `0x1a0`. -/
def mc19 (cd : Bytes) : Memory :=
  (mc18 cd).write (U256.toNat 0x1a0) (U256.toBytes 0x0)

theorem mc19_size (cd : Bytes) : (mc19 cd).size = 960 :=
  (size_mstore (mc18_size cd) (by decide) (U256.toNat 0x1a0) 0x0).trans
    (by decide +kernel)

/-! ### The words the walk reads back -/

theorem mc1_w40 :
    mc1.wordAt (U256.toNat 0x40) = 0x80 :=
  by decide +kernel

theorem mc5_w40 :
    mc5.wordAt (U256.toNat 0x40) = 0xe0 :=
  by decide +kernel

theorem mc7_w80 (cd : Bytes) :
    (mc7 cd).wordAt (U256.toNat 0x80) = 0x2 :=
  (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x104) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x80) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (by decide +kernel : mc5.wordAt (U256.toNat 0x80) = 0x2)

theorem mc8_w80 (cd : Bytes) :
    (mc8 cd).wordAt (U256.toNat 0x80) = 0x2 :=
  (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0xa0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x104) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x80) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (by decide +kernel : mc5.wordAt (U256.toNat 0x80) = 0x2)

theorem mc8_w40 (cd : Bytes) :
    (mc8 cd).wordAt (U256.toNat 0x40) = 0xe0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0xa0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x104) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x40) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (by decide +kernel : mc5.wordAt (U256.toNat 0x40) = 0xe0)

theorem mc10_w80 (cd : Bytes) :
    (mc10 cd).wordAt (U256.toNat 0x80) = 0x2 :=
  (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x80) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0xa0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x104) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x80) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (by decide +kernel : mc5.wordAt (U256.toNat 0x80) = 0x2)

theorem mc11_w80 (cd : Bytes) :
    (mc11 cd).wordAt (U256.toNat 0x80) = 0x2 :=
  (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0xc0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x80) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0xa0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x104) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x80) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (by decide +kernel : mc5.wordAt (U256.toNat 0x80) = 0x2)

theorem mc11_w40 (cd : Bytes) :
    (mc11 cd).wordAt (U256.toNat 0x40) = 0xe0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0xc0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x40) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0xa0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x40) (U256.toNat 0x104) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x40) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (by decide +kernel : mc5.wordAt (U256.toNat 0x40) = 0xe0)

theorem mc12_w80 (cd : Bytes) :
    (mc12 cd).wordAt (U256.toNat 0x80) = 0x2 :=
  (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0xe0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0xc0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x80) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0xa0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x80) (U256.toNat 0x104) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x80) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (by decide +kernel : mc5.wordAt (U256.toNat 0x80) = 0x2)

theorem mc14_wa0 (cd : Bytes) :
    (mc14 cd).wordAt (U256.toNat 0xa0) = 0x60 :=
  (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0x100) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0xe0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0xc0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xa0) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0xa0) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    wordAt_mstore _ (U256.toNat 0xa0) _

theorem mc14_w60 (cd : Bytes) :
    (mc14 cd).wordAt (U256.toNat 0x60) = 0x0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x100) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0xe0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0xc0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x60) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0xa0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x104) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x60) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (by decide +kernel : mc5.wordAt (U256.toNat 0x60) = 0x0)

theorem mc17_wc0 (cd : Bytes) :
    (mc17 cd).wordAt (U256.toNat 0xc0) = 0x60 :=
  (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0x100) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xc0) (U256.toNat 0xe0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0xc0) _

theorem mc17_w60 (cd : Bytes) :
    (mc17 cd).wordAt (U256.toNat 0x60) = 0x0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x100) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0xe0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0xc0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x384) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x60) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0xa0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x60) (U256.toNat 0x104) _ (by decide +kernel)).trans <|
    (Memory.wordAt_write_disjoint _ (U256.toNat 0x60) (U256.toNat 0xe0) _
      (by rw [sliceD_length]; decide)).trans <|
    (by decide +kernel : mc5.wordAt (U256.toNat 0x60) = 0x0)

theorem mc19_we0 (cd : Bytes) :
    (mc19 cd).wordAt (U256.toNat 0xe0) = 0x20 :=
  (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0xe0) (U256.toNat 0x100) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0xe0) _

theorem mc19_w100 (cd : Bytes) :
    (mc19 cd).wordAt (U256.toNat 0x100) = 0x2 :=
  (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x100) (U256.toNat 0x120) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x100) _

theorem mc19_w120 (cd : Bytes) :
    (mc19 cd).wordAt (U256.toNat 0x120) = 0x40 :=
  (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x120) (U256.toNat 0x160) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x120) _

theorem mc19_w140 (cd : Bytes) :
    (mc19 cd).wordAt (U256.toNat 0x140) = 0x60 :=
  (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x140) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x140) _

theorem mc19_w160 (cd : Bytes) :
    (mc19 cd).wordAt (U256.toNat 0x160) = 0x0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x140) _ (by decide +kernel)).trans <|
    (wordAt_mstore_ne _ (U256.toNat 0x160) (U256.toNat 0x180) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x160) _

theorem mc19_w180 (cd : Bytes) :
    (mc19 cd).wordAt (U256.toNat 0x180) = 0x0 :=
  (wordAt_mstore_ne _ (U256.toNat 0x180) (U256.toNat 0x1a0) _ (by decide +kernel)).trans <|
    wordAt_mstore _ (U256.toNat 0x180) _

end Blanc.Lift.UniswapV4.PositionManager.GasMulticall
