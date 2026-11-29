import Blanc.Lift.UniswapV4.PoolManager.TransferSite

/-!
# The `unlockCallback` site (`0x234b`): its straight-line stretches

Goal `blanc-uniswap-line-v1`, unit F6 (`RuleBook.CallFacts.classifies`), at frame level, for every
run of a manager frame. `unlock` reaches its `CALL` at `0x234b` in three straight-line stretches,
read backwards here (`spine_backT` over `unlockTable`) and forwards through their steps:

* `unlock_segE` (`0x22e4`..`0x2344`): `tstore(lock, 1)`; `mstore(fmp, 0x91dd7346 << 224)`;
  `mstore(fmp + 4, 0x20)`; the encoder is entered with `dst = fmp + 0x24` over the words the
  `CALL` reads after its return;
* `unlock_segC` (`0x306c`..`0x30a9`, the shared ABI encoder of a calldata `bytes`): the length at
  `dst`, the bytes after it, a zero word after them, and the padded end returned to `ra`;
* `unlock_segA` (`0x2345`..`0x234b`): `call(gas(), caller(), 0, fmp, end - fmp, fmp, 0)`.

The two jumps between them (the encoder's return to `0x2345` and its entry from `0x2344`) are named
by the census `unlockIn` (`UnlockIn.lean`); `UnlockSite.lean` joins the stretches.
-/

namespace Blanc.Lift.UniswapV4.PoolManager

open Jaune Blanc.Lift Blanc.Chain

/-- The transient lock slot. -/
abbrev lockSlotW : U256 := Bytes.toU256 [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84, 0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23]

/-- `unlockCallback(bytes)`'s selector word (`0x91dd7346 << 224`). -/
abbrev unlockSelW : U256 := Bytes.toU256 [0x91, 0xdd, 0x73, 0x46, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]

/-- `not 31`, the mask rounding a length up to words. -/
abbrev notMask31W : U256 := Bytes.toU256 [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0]

/-! ### Reading backwards -/

/-- Straight-line predecessors on the way to the `unlockCallback` site. -/
def unlockTable : List (Nat × Nat) :=
  [(0x2344, 0x2341),
   (0x2341, 0x2340),
   (0x2340, 0x233f),
   (0x233f, 0x233e),
   (0x233e, 0x233c),
   (0x233c, 0x233b),
   (0x233b, 0x233a),
   (0x233a, 0x2339),
   (0x2339, 0x2337),
   (0x2337, 0x2335),
   (0x2335, 0x2334),
   (0x2334, 0x2333),
   (0x2333, 0x2312),
   (0x2312, 0x2311),
   (0x2311, 0x2310),
   (0x2310, 0x230f),
   (0x230f, 0x230e),
   (0x230e, 0x230d),
   (0x230d, 0x230c),
   (0x230c, 0x230a),
   (0x230a, 0x2309),
   (0x2309, 0x22e8),
   (0x22e8, 0x22e6),
   (0x22e6, 0x22e5),
   (0x22e5, 0x22e4),
   (0x30a9, 0x30a8),
   (0x30a8, 0x30a7),
   (0x30a7, 0x30a6),
   (0x30a6, 0x30a5),
   (0x30a5, 0x30a4),
   (0x30a4, 0x30a3),
   (0x30a3, 0x30a2),
   (0x30a2, 0x30a1),
   (0x30a1, 0x30a0),
   (0x30a0, 0x309f),
   (0x309f, 0x309e),
   (0x309e, 0x309d),
   (0x309d, 0x309c),
   (0x309c, 0x309b),
   (0x309b, 0x309a),
   (0x309a, 0x3099),
   (0x3099, 0x3098),
   (0x3098, 0x3097),
   (0x3097, 0x3096),
   (0x3096, 0x3095),
   (0x3095, 0x3074),
   (0x3074, 0x3073),
   (0x3073, 0x3072),
   (0x3072, 0x3070),
   (0x3070, 0x306f),
   (0x306f, 0x306d),
   (0x306d, 0x306c),
   (0x234b, 0x234a),
   (0x234a, 0x2349),
   (0x2349, 0x2348),
   (0x2348, 0x2347),
   (0x2347, 0x2346),
   (0x2346, 0x2345)]

theorem code_predUnlock :
    startsAllAt (predOkT unlockTable) 0 (starts code.data.toList 0) code.data.toList = true := by
  decide +kernel

/-! ### Position facts -/

theorem tb_2344 : unlockTable.lookup 0x2344 = some 0x2341 ∧ jumpable code 0x2344 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2341 : unlockTable.lookup 0x2341 = some 0x2340 ∧ jumpable code 0x2341 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2340 : unlockTable.lookup 0x2340 = some 0x233f ∧ jumpable code 0x2340 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_233f : unlockTable.lookup 0x233f = some 0x233e ∧ jumpable code 0x233f = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_233e : unlockTable.lookup 0x233e = some 0x233c ∧ jumpable code 0x233e = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_233c : unlockTable.lookup 0x233c = some 0x233b ∧ jumpable code 0x233c = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_233b : unlockTable.lookup 0x233b = some 0x233a ∧ jumpable code 0x233b = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_233a : unlockTable.lookup 0x233a = some 0x2339 ∧ jumpable code 0x233a = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2339 : unlockTable.lookup 0x2339 = some 0x2337 ∧ jumpable code 0x2339 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2337 : unlockTable.lookup 0x2337 = some 0x2335 ∧ jumpable code 0x2337 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2335 : unlockTable.lookup 0x2335 = some 0x2334 ∧ jumpable code 0x2335 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2334 : unlockTable.lookup 0x2334 = some 0x2333 ∧ jumpable code 0x2334 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2333 : unlockTable.lookup 0x2333 = some 0x2312 ∧ jumpable code 0x2333 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2312 : unlockTable.lookup 0x2312 = some 0x2311 ∧ jumpable code 0x2312 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2311 : unlockTable.lookup 0x2311 = some 0x2310 ∧ jumpable code 0x2311 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2310 : unlockTable.lookup 0x2310 = some 0x230f ∧ jumpable code 0x2310 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_230f : unlockTable.lookup 0x230f = some 0x230e ∧ jumpable code 0x230f = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_230e : unlockTable.lookup 0x230e = some 0x230d ∧ jumpable code 0x230e = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_230d : unlockTable.lookup 0x230d = some 0x230c ∧ jumpable code 0x230d = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_230c : unlockTable.lookup 0x230c = some 0x230a ∧ jumpable code 0x230c = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_230a : unlockTable.lookup 0x230a = some 0x2309 ∧ jumpable code 0x230a = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2309 : unlockTable.lookup 0x2309 = some 0x22e8 ∧ jumpable code 0x2309 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_22e8 : unlockTable.lookup 0x22e8 = some 0x22e6 ∧ jumpable code 0x22e8 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_22e6 : unlockTable.lookup 0x22e6 = some 0x22e5 ∧ jumpable code 0x22e6 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_22e5 : unlockTable.lookup 0x22e5 = some 0x22e4 ∧ jumpable code 0x22e5 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem to_22e4 : nextAtD decT 0x22e4 (.push [] (by decide)) = true := by decide +kernel

theorem to_22e5 : nextAtD decT 0x22e5 (.plain (.swap 1)) = true := by decide +kernel

theorem to_22e6 : nextAtD decT 0x22e6 (.push [0x01] (by decide)) = true := by decide +kernel

theorem to_22e8 : nextAtD decT 0x22e8 (.push [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84, 0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] (by decide)) = true := by decide +kernel

theorem to_2309 : nextAtD decT 0x2309 (.plain .tstore) = true := by decide +kernel

theorem to_230a : nextAtD decT 0x230a (.push [0x40] (by decide)) = true := by decide +kernel

theorem to_230c : nextAtD decT 0x230c (.plain .mload) = true := by decide +kernel

theorem to_230d : nextAtD decT 0x230d (.plain (.swap 3)) = true := by decide +kernel

theorem to_230e : nextAtD decT 0x230e (.plain (.dup 4)) = true := by decide +kernel

theorem to_230f : nextAtD decT 0x230f (.plain (.swap 2)) = true := by decide +kernel

theorem to_2310 : nextAtD decT 0x2310 (.plain (.dup 3)) = true := by decide +kernel

theorem to_2311 : nextAtD decT 0x2311 (.plain (.swap 2)) = true := by decide +kernel

theorem to_2312 : nextAtD decT 0x2312 (.push [0x91, 0xdd, 0x73, 0x46, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) = true := by decide +kernel

theorem to_2333 : nextAtD decT 0x2333 (.plain (.dup 4)) = true := by decide +kernel

theorem to_2334 : nextAtD decT 0x2334 (.plain .mstore) = true := by decide +kernel

theorem to_2335 : nextAtD decT 0x2335 (.push [0x20] (by decide)) = true := by decide +kernel

theorem to_2337 : nextAtD decT 0x2337 (.push [0x04] (by decide)) = true := by decide +kernel

theorem to_2339 : nextAtD decT 0x2339 (.plain (.dup 5)) = true := by decide +kernel

theorem to_233a : nextAtD decT 0x233a (.plain .add) = true := by decide +kernel

theorem to_233b : nextAtD decT 0x233b (.plain .mstore) = true := by decide +kernel

theorem to_233c : nextAtD decT 0x233c (.push [0x24] (by decide)) = true := by decide +kernel

theorem to_233e : nextAtD decT 0x233e (.plain (.dup 4)) = true := by decide +kernel

theorem to_233f : nextAtD decT 0x233f (.plain .add) = true := by decide +kernel

theorem to_2340 : nextAtD decT 0x2340 (.plain (.swap 1)) = true := by decide +kernel

theorem to_2341 : nextAtD decT 0x2341 (.push [0x30, 0x6c] (by decide)) = true := by decide +kernel

theorem tb_30a9 : unlockTable.lookup 0x30a9 = some 0x30a8 ∧ jumpable code 0x30a9 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_30a8 : unlockTable.lookup 0x30a8 = some 0x30a7 ∧ jumpable code 0x30a8 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_30a7 : unlockTable.lookup 0x30a7 = some 0x30a6 ∧ jumpable code 0x30a7 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_30a6 : unlockTable.lookup 0x30a6 = some 0x30a5 ∧ jumpable code 0x30a6 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_30a5 : unlockTable.lookup 0x30a5 = some 0x30a4 ∧ jumpable code 0x30a5 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_30a4 : unlockTable.lookup 0x30a4 = some 0x30a3 ∧ jumpable code 0x30a4 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_30a3 : unlockTable.lookup 0x30a3 = some 0x30a2 ∧ jumpable code 0x30a3 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_30a2 : unlockTable.lookup 0x30a2 = some 0x30a1 ∧ jumpable code 0x30a2 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_30a1 : unlockTable.lookup 0x30a1 = some 0x30a0 ∧ jumpable code 0x30a1 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_30a0 : unlockTable.lookup 0x30a0 = some 0x309f ∧ jumpable code 0x30a0 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_309f : unlockTable.lookup 0x309f = some 0x309e ∧ jumpable code 0x309f = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_309e : unlockTable.lookup 0x309e = some 0x309d ∧ jumpable code 0x309e = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_309d : unlockTable.lookup 0x309d = some 0x309c ∧ jumpable code 0x309d = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_309c : unlockTable.lookup 0x309c = some 0x309b ∧ jumpable code 0x309c = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_309b : unlockTable.lookup 0x309b = some 0x309a ∧ jumpable code 0x309b = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_309a : unlockTable.lookup 0x309a = some 0x3099 ∧ jumpable code 0x309a = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3099 : unlockTable.lookup 0x3099 = some 0x3098 ∧ jumpable code 0x3099 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3098 : unlockTable.lookup 0x3098 = some 0x3097 ∧ jumpable code 0x3098 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3097 : unlockTable.lookup 0x3097 = some 0x3096 ∧ jumpable code 0x3097 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3096 : unlockTable.lookup 0x3096 = some 0x3095 ∧ jumpable code 0x3096 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3095 : unlockTable.lookup 0x3095 = some 0x3074 ∧ jumpable code 0x3095 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3074 : unlockTable.lookup 0x3074 = some 0x3073 ∧ jumpable code 0x3074 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3073 : unlockTable.lookup 0x3073 = some 0x3072 ∧ jumpable code 0x3073 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3072 : unlockTable.lookup 0x3072 = some 0x3070 ∧ jumpable code 0x3072 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_3070 : unlockTable.lookup 0x3070 = some 0x306f ∧ jumpable code 0x3070 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_306f : unlockTable.lookup 0x306f = some 0x306d ∧ jumpable code 0x306f = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_306d : unlockTable.lookup 0x306d = some 0x306c ∧ jumpable code 0x306d = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem op_306c : Blanc.V4.managerCode.getOp 0x306c = some (.jump .jumpdest) :=
  getOp_managerCode_jump (by decide +kernel)

theorem to_306d : nextAtD decT 0x306d (.push [0x1f] (by decide)) = true := by decide +kernel

theorem to_306f : nextAtD decT 0x306f (.plain (.dup 2)) = true := by decide +kernel

theorem to_3070 : nextAtD decT 0x3070 (.push [0x20] (by decide)) = true := by decide +kernel

theorem to_3072 : nextAtD decT 0x3072 (.plain (.swap 4)) = true := by decide +kernel

theorem to_3073 : nextAtD decT 0x3073 (.plain (.swap 3)) = true := by decide +kernel

theorem to_3074 : nextAtD decT 0x3074 (.push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide)) = true := by decide +kernel

theorem to_3095 : nextAtD decT 0x3095 (.plain (.swap 3)) = true := by decide +kernel

theorem to_3096 : nextAtD decT 0x3096 (.plain (.dup 1)) = true := by decide +kernel

theorem to_3097 : nextAtD decT 0x3097 (.plain (.dup 6)) = true := by decide +kernel

theorem to_3098 : nextAtD decT 0x3098 (.plain .mstore) = true := by decide +kernel

theorem to_3099 : nextAtD decT 0x3099 (.plain (.dup 6)) = true := by decide +kernel

theorem to_309a : nextAtD decT 0x309a (.plain (.dup 6)) = true := by decide +kernel

theorem to_309b : nextAtD decT 0x309b (.plain .add) = true := by decide +kernel

theorem to_309c : nextAtD decT 0x309c (.plain .calldatacopy) = true := by decide +kernel

theorem to_309d : nextAtD decT 0x309d (.push [] (by decide)) = true := by decide +kernel

theorem to_309e : nextAtD decT 0x309e (.plain (.dup 5)) = true := by decide +kernel

theorem to_309f : nextAtD decT 0x309f (.plain (.dup 2)) = true := by decide +kernel

theorem to_30a0 : nextAtD decT 0x30a0 (.plain (.dup 6)) = true := by decide +kernel

theorem to_30a1 : nextAtD decT 0x30a1 (.plain .add) = true := by decide +kernel

theorem to_30a2 : nextAtD decT 0x30a2 (.plain .add) = true := by decide +kernel

theorem to_30a3 : nextAtD decT 0x30a3 (.plain .mstore) = true := by decide +kernel

theorem to_30a4 : nextAtD decT 0x30a4 (.plain .add) = true := by decide +kernel

theorem to_30a5 : nextAtD decT 0x30a5 (.plain .and) = true := by decide +kernel

theorem to_30a6 : nextAtD decT 0x30a6 (.plain .add) = true := by decide +kernel

theorem to_30a7 : nextAtD decT 0x30a7 (.plain .add) = true := by decide +kernel

theorem to_30a8 : nextAtD decT 0x30a8 (.plain (.swap 0)) = true := by decide +kernel

theorem tb_234b : unlockTable.lookup 0x234b = some 0x234a ∧ jumpable code 0x234b = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_234a : unlockTable.lookup 0x234a = some 0x2349 ∧ jumpable code 0x234a = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2349 : unlockTable.lookup 0x2349 = some 0x2348 ∧ jumpable code 0x2349 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2348 : unlockTable.lookup 0x2348 = some 0x2347 ∧ jumpable code 0x2348 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2347 : unlockTable.lookup 0x2347 = some 0x2346 ∧ jumpable code 0x2347 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem tb_2346 : unlockTable.lookup 0x2346 = some 0x2345 ∧ jumpable code 0x2346 = false :=
  ⟨by decide +kernel, by decide +kernel⟩

theorem op_2345 : Blanc.V4.managerCode.getOp 0x2345 = some (.jump .jumpdest) :=
  getOp_managerCode_jump (by decide +kernel)

theorem to_2346 : nextAtD decT 0x2346 (.plain .sub) = true := by decide +kernel

theorem to_2347 : nextAtD decT 0x2347 (.plain (.dup 1)) = true := by decide +kernel

theorem to_2348 : nextAtD decT 0x2348 (.plain (.dup 3)) = true := by decide +kernel

theorem to_2349 : nextAtD decT 0x2349 (.plain .caller) = true := by decide +kernel

theorem to_234a : nextAtD decT 0x234a (.plain .gas) = true := by decide +kernel

/-! ### The three straight-line stretches -/

/-- **`unlock` before the encoder** (`0x22e4`..`0x2344`): the lock flag is set, the selector is
stored at the free pointer and the `bytes` offset `0x20` after it, and the encoder is entered with
its four arguments over the free pointer, the free pointer, `0` and the free pointer. -/
theorem unlock_segE {F y : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hy : y ∈ Frame.Run.spine F.run) (hyp : y.start.pc = 0x2344) :
    ∃ (A B C fmp : U256) (R : List U256) (M : Memory),
      y.start.state.stack = Bytes.toU256 [0x30, 0x6c] :: A :: B :: (fmp + Bytes.toU256 [0x24]) :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R ∧
      y.start.state.memory = ((((M).write (fmp).toNat (unlockSelW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat (Bytes.toU256 [0x20]).toBytes) ∧
      ∃ z ∈ Frame.Run.spine F.run, z.start.state.memory = M.write fmp.toNat unlockSelW.toBytes := by
  obtain ⟨e24, es24, ee24, ep24, ec24⟩ := spine_backT code_predUnlock hcode hpc hy hyp (by decide) tb_2344
  obtain ⟨e23, es23, ee23, ep23, ec23⟩ := spine_backT code_predUnlock hcode hpc es24 ep24 (by decide) tb_2341
  obtain ⟨e22, es22, ee22, ep22, ec22⟩ := spine_backT code_predUnlock hcode hpc es23 ep23 (by decide) tb_2340
  obtain ⟨e21, es21, ee21, ep21, ec21⟩ := spine_backT code_predUnlock hcode hpc es22 ep22 (by decide) tb_233f
  obtain ⟨e20, es20, ee20, ep20, ec20⟩ := spine_backT code_predUnlock hcode hpc es21 ep21 (by decide) tb_233e
  obtain ⟨e19, es19, ee19, ep19, ec19⟩ := spine_backT code_predUnlock hcode hpc es20 ep20 (by decide) tb_233c
  obtain ⟨e18, es18, ee18, ep18, ec18⟩ := spine_backT code_predUnlock hcode hpc es19 ep19 (by decide) tb_233b
  obtain ⟨e17, es17, ee17, ep17, ec17⟩ := spine_backT code_predUnlock hcode hpc es18 ep18 (by decide) tb_233a
  obtain ⟨e16, es16, ee16, ep16, ec16⟩ := spine_backT code_predUnlock hcode hpc es17 ep17 (by decide) tb_2339
  obtain ⟨e15, es15, ee15, ep15, ec15⟩ := spine_backT code_predUnlock hcode hpc es16 ep16 (by decide) tb_2337
  obtain ⟨e14, es14, ee14, ep14, ec14⟩ := spine_backT code_predUnlock hcode hpc es15 ep15 (by decide) tb_2335
  obtain ⟨e13, es13, ee13, ep13, ec13⟩ := spine_backT code_predUnlock hcode hpc es14 ep14 (by decide) tb_2334
  obtain ⟨e12, es12, ee12, ep12, ec12⟩ := spine_backT code_predUnlock hcode hpc es13 ep13 (by decide) tb_2333
  obtain ⟨e11, es11, ee11, ep11, ec11⟩ := spine_backT code_predUnlock hcode hpc es12 ep12 (by decide) tb_2312
  obtain ⟨e10, es10, ee10, ep10, ec10⟩ := spine_backT code_predUnlock hcode hpc es11 ep11 (by decide) tb_2311
  obtain ⟨e9, es9, ee9, ep9, ec9⟩ := spine_backT code_predUnlock hcode hpc es10 ep10 (by decide) tb_2310
  obtain ⟨e8, es8, ee8, ep8, ec8⟩ := spine_backT code_predUnlock hcode hpc es9 ep9 (by decide) tb_230f
  obtain ⟨e7, es7, ee7, ep7, ec7⟩ := spine_backT code_predUnlock hcode hpc es8 ep8 (by decide) tb_230e
  obtain ⟨e6, es6, ee6, ep6, ec6⟩ := spine_backT code_predUnlock hcode hpc es7 ep7 (by decide) tb_230d
  obtain ⟨e5, es5, ee5, ep5, ec5⟩ := spine_backT code_predUnlock hcode hpc es6 ep6 (by decide) tb_230c
  obtain ⟨e4, es4, ee4, ep4, ec4⟩ := spine_backT code_predUnlock hcode hpc es5 ep5 (by decide) tb_230a
  obtain ⟨e3, es3, ee3, ep3, ec3⟩ := spine_backT code_predUnlock hcode hpc es4 ep4 (by decide) tb_2309
  obtain ⟨e2, es2, ee2, ep2, ec2⟩ := spine_backT code_predUnlock hcode hpc es3 ep3 (by decide) tb_22e8
  obtain ⟨e1, es1, ee1, ep1, ec1⟩ := spine_backT code_predUnlock hcode hpc es2 ep2 (by decide) tb_22e6
  obtain ⟨e0, es0, ee0, ep0, ec0⟩ := spine_backT code_predUnlock hcode hpc es1 ep1 (by decide) tb_22e5
  generalize eh0' : e0.start.state.stack = R
  have eh0 : e0.start.state.stack = R := eh0'
  have er0 := run_of_parentNext ee0 ec0 (n := .push [] (by decide)) (by rw [ep0]; exact to_22e4)
  have et0 := step_push er0
  have eh1 : e1.start.state.stack = Bytes.toU256 [] :: R := by rw [et0.1, eh0]
  have er1 := run_of_parentNext ee1 ec1 (n := .plain (.swap 1)) (by rw [ep1]; exact to_22e5)
  obtain ⟨v1, hv1⟩ := swap_run_getElem er1
  rw [eh1] at hv1
  rcases R with _ | ⟨A, R⟩
  · nomatch hv1
  rcases R with _ | ⟨B, R⟩
  · nomatch hv1
  have et1 := step_swap (y := B) eh1 rfl er1
  have eh2 : e2.start.state.stack = B :: A :: Bytes.toU256 [] :: R := et1.1
  have er2 := run_of_parentNext ee2 ec2 (n := .push [0x01] (by decide)) (by rw [ep2]; exact to_22e6)
  have et2 := step_push er2
  have eh3 : e3.start.state.stack = Bytes.toU256 [0x01] :: B :: A :: Bytes.toU256 [] :: R := by rw [et2.1, eh2]
  have er3 := run_of_parentNext ee3 ec3 (n := .push [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84, 0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] (by decide)) (by rw [ep3]; exact to_22e8)
  have et3 := step_push er3
  have eh4 : e4.start.state.stack = lockSlotW :: Bytes.toU256 [0x01] :: B :: A :: Bytes.toU256 [] :: R := by rw [et3.1, eh3]
  have er4 := run_of_parentNext ee4 ec4 (n := .plain .tstore) (by rw [ep4]; exact to_2309)
  have et4 := step_tstore eh4 er4
  have eh5 : e5.start.state.stack = B :: A :: Bytes.toU256 [] :: R := et4.1
  have er5 := run_of_parentNext ee5 ec5 (n := .push [0x40] (by decide)) (by rw [ep5]; exact to_230a)
  have et5 := step_push er5
  have eh6 : e6.start.state.stack = Bytes.toU256 [0x40] :: B :: A :: Bytes.toU256 [] :: R := by rw [et5.1, eh5]
  have er6 := run_of_parentNext ee6 ec6 (n := .plain .mload) (by rw [ep6]; exact to_230c)
  have et6 := step_mload eh6 er6
  have eh7 := et6.1
  generalize e6.start.state.memory.wordAt (Bytes.toU256 [0x40]).toNat = fmp at eh7
  have em7 : e7.start.state.memory = e7.start.state.memory := rfl
  have er7 := run_of_parentNext ee7 ec7 (n := .plain (.swap 3)) (by rw [ep7]; exact to_230d)
  obtain ⟨v7, hv7⟩ := swap_run_getElem er7
  rw [eh7] at hv7
  rcases R with _ | ⟨C, R⟩
  · nomatch hv7
  have et7 := step_swap (y := C) eh7 rfl er7
  have eh8 : e8.start.state.stack = C :: B :: A :: Bytes.toU256 [] :: fmp :: R := et7.1
  have em8 : e8.start.state.memory = e7.start.state.memory := by rw [et7.2.1, em7]
  have er8 := run_of_parentNext ee8 ec8 (n := .plain (.dup 4)) (by rw [ep8]; exact to_230e)
  have et8 := step_dup (by rw [eh8]; rfl) er8
  have eh9 : e9.start.state.stack = fmp :: C :: B :: A :: Bytes.toU256 [] :: fmp :: R := by rw [et8.1, eh8]
  have em9 : e9.start.state.memory = e7.start.state.memory := by rw [et8.2.1, em8]
  have er9 := run_of_parentNext ee9 ec9 (n := .plain (.swap 2)) (by rw [ep9]; exact to_230f)
  have et9 := step_swap (y := A) eh9 rfl er9
  have eh10 : e10.start.state.stack = A :: C :: B :: fmp :: Bytes.toU256 [] :: fmp :: R := et9.1
  have em10 : e10.start.state.memory = e7.start.state.memory := by rw [et9.2.1, em9]
  have er10 := run_of_parentNext ee10 ec10 (n := .plain (.dup 3)) (by rw [ep10]; exact to_2310)
  have et10 := step_dup (by rw [eh10]; rfl) er10
  have eh11 : e11.start.state.stack = fmp :: A :: C :: B :: fmp :: Bytes.toU256 [] :: fmp :: R := by rw [et10.1, eh10]
  have em11 : e11.start.state.memory = e7.start.state.memory := by rw [et10.2.1, em10]
  have er11 := run_of_parentNext ee11 ec11 (n := .plain (.swap 2)) (by rw [ep11]; exact to_2311)
  have et11 := step_swap (y := B) eh11 rfl er11
  have eh12 : e12.start.state.stack = B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := et11.1
  have em12 : e12.start.state.memory = e7.start.state.memory := by rw [et11.2.1, em11]
  have er12 := run_of_parentNext ee12 ec12 (n := .push [0x91, 0xdd, 0x73, 0x46, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide)) (by rw [ep12]; exact to_2312)
  have et12 := step_push er12
  have eh13 : e13.start.state.stack = unlockSelW :: B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := by rw [et12.1, eh12]
  have em13 : e13.start.state.memory = e7.start.state.memory := by rw [et12.2.1, em12]
  have er13 := run_of_parentNext ee13 ec13 (n := .plain (.dup 4)) (by rw [ep13]; exact to_2333)
  have et13 := step_dup (by rw [eh13]; rfl) er13
  have eh14 : e14.start.state.stack = fmp :: unlockSelW :: B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := by rw [et13.1, eh13]
  have em14 : e14.start.state.memory = e7.start.state.memory := by rw [et13.2.1, em13]
  have er14 := run_of_parentNext ee14 ec14 (n := .plain .mstore) (by rw [ep14]; exact to_2334)
  have et14 := step_mstore eh14 er14
  have eh15 : e15.start.state.stack = B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := et14.1
  have em15 : e15.start.state.memory = ((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes) := by rw [et14.2.1, em14]
  have er15 := run_of_parentNext ee15 ec15 (n := .push [0x20] (by decide)) (by rw [ep15]; exact to_2335)
  have et15 := step_push er15
  have eh16 : e16.start.state.stack = Bytes.toU256 [0x20] :: B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := by rw [et15.1, eh15]
  have em16 : e16.start.state.memory = ((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes) := by rw [et15.2.1, em15]
  have er16 := run_of_parentNext ee16 ec16 (n := .push [0x04] (by decide)) (by rw [ep16]; exact to_2337)
  have et16 := step_push er16
  have eh17 : e17.start.state.stack = Bytes.toU256 [0x04] :: Bytes.toU256 [0x20] :: B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := by rw [et16.1, eh16]
  have em17 : e17.start.state.memory = ((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes) := by rw [et16.2.1, em16]
  have er17 := run_of_parentNext ee17 ec17 (n := .plain (.dup 5)) (by rw [ep17]; exact to_2339)
  have et17 := step_dup (by rw [eh17]; rfl) er17
  have eh18 : e18.start.state.stack = fmp :: Bytes.toU256 [0x04] :: Bytes.toU256 [0x20] :: B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := by rw [et17.1, eh17]
  have em18 : e18.start.state.memory = ((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes) := by rw [et17.2.1, em17]
  have er18 := run_of_parentNext ee18 ec18 (n := .plain .add) (by rw [ep18]; exact to_233a)
  have et18 := step_binary (op := .add) rfl eh18 er18
  have eh19 : e19.start.state.stack = (fmp + Bytes.toU256 [0x04]) :: Bytes.toU256 [0x20] :: B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := et18.1
  have em19 : e19.start.state.memory = ((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes) := by rw [et18.2.1, em18]
  have er19 := run_of_parentNext ee19 ec19 (n := .plain .mstore) (by rw [ep19]; exact to_233b)
  have et19 := step_mstore eh19 er19
  have eh20 : e20.start.state.stack = B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := et19.1
  have em20 : e20.start.state.memory = ((((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat (Bytes.toU256 [0x20]).toBytes) := by rw [et19.2.1, em19]
  have er20 := run_of_parentNext ee20 ec20 (n := .push [0x24] (by decide)) (by rw [ep20]; exact to_233c)
  have et20 := step_push er20
  have eh21 : e21.start.state.stack = Bytes.toU256 [0x24] :: B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := by rw [et20.1, eh20]
  have em21 : e21.start.state.memory = ((((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat (Bytes.toU256 [0x20]).toBytes) := by rw [et20.2.1, em20]
  have er21 := run_of_parentNext ee21 ec21 (n := .plain (.dup 4)) (by rw [ep21]; exact to_233e)
  have et21 := step_dup (by rw [eh21]; rfl) er21
  have eh22 : e22.start.state.stack = fmp :: Bytes.toU256 [0x24] :: B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := by rw [et21.1, eh21]
  have em22 : e22.start.state.memory = ((((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat (Bytes.toU256 [0x20]).toBytes) := by rw [et21.2.1, em21]
  have er22 := run_of_parentNext ee22 ec22 (n := .plain .add) (by rw [ep22]; exact to_233f)
  have et22 := step_binary (op := .add) rfl eh22 er22
  have eh23 : e23.start.state.stack = (fmp + Bytes.toU256 [0x24]) :: B :: A :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := et22.1
  have em23 : e23.start.state.memory = ((((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat (Bytes.toU256 [0x20]).toBytes) := by rw [et22.2.1, em22]
  have er23 := run_of_parentNext ee23 ec23 (n := .plain (.swap 1)) (by rw [ep23]; exact to_2340)
  have et23 := step_swap (y := A) eh23 rfl er23
  have eh24 : e24.start.state.stack = A :: B :: (fmp + Bytes.toU256 [0x24]) :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := et23.1
  have em24 : e24.start.state.memory = ((((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat (Bytes.toU256 [0x20]).toBytes) := by rw [et23.2.1, em23]
  have er24 := run_of_parentNext ee24 ec24 (n := .push [0x30, 0x6c] (by decide)) (by rw [ep24]; exact to_2341)
  have et24 := step_push er24
  have eh25 : y.start.state.stack = Bytes.toU256 [0x30, 0x6c] :: A :: B :: (fmp + Bytes.toU256 [0x24]) :: C :: fmp :: fmp :: Bytes.toU256 [] :: fmp :: R := by rw [et24.1, eh24]
  have em25 : y.start.state.memory = ((((e7.start.state.memory).write (fmp).toNat (unlockSelW).toBytes)).write ((fmp + Bytes.toU256 [0x04])).toNat (Bytes.toU256 [0x20]).toBytes) := by rw [et24.2.1, em24]
  exact ⟨A, B, C, fmp, R, _, eh25, em25, e15, es15, em15⟩

/-- **The encoder** (`0x306c`..`0x30a9`): `abi.encode`'s `bytes` tail. The length is stored at
`dst`, the calldata bytes copied after it and a zero word stored after them; the end of the
padded tail is returned to `ra`. -/
theorem unlock_segC {F y : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hy : y ∈ Frame.Run.spine F.run) (hyp : y.start.pc = 0x30a9) :
    ∃ w ∈ Frame.Run.spine F.run, w.start.pc = 0x306c ∧ ∀ (off len dst ra : U256) (R : List U256),
      w.start.state.stack = off :: len :: dst :: ra :: R →
      y.start.state.stack = ra :: (((U256.and (len + Bytes.toU256 [0x1f]) notMask31W) + dst) + Bytes.toU256 [0x20]) :: R ∧
      y.start.state.memory = ((((((w.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0))).write (((dst + len) + Bytes.toU256 [0x20])).toNat (Bytes.toU256 []).toBytes) ∧
      ∃ z ∈ Frame.Run.spine F.run, z.start.state.memory = (((w.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0) := by
  obtain ⟨c26, cs26, ce26, cp26, cc26⟩ := spine_backT code_predUnlock hcode hpc hy hyp (by decide) tb_30a9
  obtain ⟨c25, cs25, ce25, cp25, cc25⟩ := spine_backT code_predUnlock hcode hpc cs26 cp26 (by decide) tb_30a8
  obtain ⟨c24, cs24, ce24, cp24, cc24⟩ := spine_backT code_predUnlock hcode hpc cs25 cp25 (by decide) tb_30a7
  obtain ⟨c23, cs23, ce23, cp23, cc23⟩ := spine_backT code_predUnlock hcode hpc cs24 cp24 (by decide) tb_30a6
  obtain ⟨c22, cs22, ce22, cp22, cc22⟩ := spine_backT code_predUnlock hcode hpc cs23 cp23 (by decide) tb_30a5
  obtain ⟨c21, cs21, ce21, cp21, cc21⟩ := spine_backT code_predUnlock hcode hpc cs22 cp22 (by decide) tb_30a4
  obtain ⟨c20, cs20, ce20, cp20, cc20⟩ := spine_backT code_predUnlock hcode hpc cs21 cp21 (by decide) tb_30a3
  obtain ⟨c19, cs19, ce19, cp19, cc19⟩ := spine_backT code_predUnlock hcode hpc cs20 cp20 (by decide) tb_30a2
  obtain ⟨c18, cs18, ce18, cp18, cc18⟩ := spine_backT code_predUnlock hcode hpc cs19 cp19 (by decide) tb_30a1
  obtain ⟨c17, cs17, ce17, cp17, cc17⟩ := spine_backT code_predUnlock hcode hpc cs18 cp18 (by decide) tb_30a0
  obtain ⟨c16, cs16, ce16, cp16, cc16⟩ := spine_backT code_predUnlock hcode hpc cs17 cp17 (by decide) tb_309f
  obtain ⟨c15, cs15, ce15, cp15, cc15⟩ := spine_backT code_predUnlock hcode hpc cs16 cp16 (by decide) tb_309e
  obtain ⟨c14, cs14, ce14, cp14, cc14⟩ := spine_backT code_predUnlock hcode hpc cs15 cp15 (by decide) tb_309d
  obtain ⟨c13, cs13, ce13, cp13, cc13⟩ := spine_backT code_predUnlock hcode hpc cs14 cp14 (by decide) tb_309c
  obtain ⟨c12, cs12, ce12, cp12, cc12⟩ := spine_backT code_predUnlock hcode hpc cs13 cp13 (by decide) tb_309b
  obtain ⟨c11, cs11, ce11, cp11, cc11⟩ := spine_backT code_predUnlock hcode hpc cs12 cp12 (by decide) tb_309a
  obtain ⟨c10, cs10, ce10, cp10, cc10⟩ := spine_backT code_predUnlock hcode hpc cs11 cp11 (by decide) tb_3099
  obtain ⟨c9, cs9, ce9, cp9, cc9⟩ := spine_backT code_predUnlock hcode hpc cs10 cp10 (by decide) tb_3098
  obtain ⟨c8, cs8, ce8, cp8, cc8⟩ := spine_backT code_predUnlock hcode hpc cs9 cp9 (by decide) tb_3097
  obtain ⟨c7, cs7, ce7, cp7, cc7⟩ := spine_backT code_predUnlock hcode hpc cs8 cp8 (by decide) tb_3096
  obtain ⟨c6, cs6, ce6, cp6, cc6⟩ := spine_backT code_predUnlock hcode hpc cs7 cp7 (by decide) tb_3095
  obtain ⟨c5, cs5, ce5, cp5, cc5⟩ := spine_backT code_predUnlock hcode hpc cs6 cp6 (by decide) tb_3074
  obtain ⟨c4, cs4, ce4, cp4, cc4⟩ := spine_backT code_predUnlock hcode hpc cs5 cp5 (by decide) tb_3073
  obtain ⟨c3, cs3, ce3, cp3, cc3⟩ := spine_backT code_predUnlock hcode hpc cs4 cp4 (by decide) tb_3072
  obtain ⟨c2, cs2, ce2, cp2, cc2⟩ := spine_backT code_predUnlock hcode hpc cs3 cp3 (by decide) tb_3070
  obtain ⟨c1, cs1, ce1, cp1, cc1⟩ := spine_backT code_predUnlock hcode hpc cs2 cp2 (by decide) tb_306f
  obtain ⟨c0, cs0, ce0, cp0, cc0⟩ := spine_backT code_predUnlock hcode hpc cs1 cp1 (by decide) tb_306d
  refine ⟨c0, cs0, cp0, ?_⟩
  intro off len dst ra R ch0
  have cm0 : c0.start.state.memory = c0.start.state.memory := rfl
  obtain ⟨jr0, jh0, jp0, js0⟩ := parentNext_jumpOp (by rw [cc0, cp0]; exact op_306c) ce0
  have ch1 : c1.start.state.stack = off :: len :: dst :: ra :: R := by
    rw [← js0, (jumpdest_run jh0).2.2.stack_eq, ch0]
  have cm1 : c1.start.state.memory = c0.start.state.memory := by rw [← js0, (jumpdest_run jh0).2.2.memory_eq, cm0]
  have cr1 := run_of_parentNext ce1 cc1 (n := .push [0x1f] (by decide)) (by rw [cp1]; exact to_306d)
  have ct1 := step_push cr1
  have ch2 : c2.start.state.stack = Bytes.toU256 [0x1f] :: off :: len :: dst :: ra :: R := by rw [ct1.1, ch1]
  have cm2 : c2.start.state.memory = c0.start.state.memory := by rw [ct1.2.1, cm1]
  have cr2 := run_of_parentNext ce2 cc2 (n := .plain (.dup 2)) (by rw [cp2]; exact to_306f)
  have ct2 := step_dup (by rw [ch2]; rfl) cr2
  have ch3 : c3.start.state.stack = len :: Bytes.toU256 [0x1f] :: off :: len :: dst :: ra :: R := by rw [ct2.1, ch2]
  have cm3 : c3.start.state.memory = c0.start.state.memory := by rw [ct2.2.1, cm2]
  have cr3 := run_of_parentNext ce3 cc3 (n := .push [0x20] (by decide)) (by rw [cp3]; exact to_3070)
  have ct3 := step_push cr3
  have ch4 : c4.start.state.stack = Bytes.toU256 [0x20] :: len :: Bytes.toU256 [0x1f] :: off :: len :: dst :: ra :: R := by rw [ct3.1, ch3]
  have cm4 : c4.start.state.memory = c0.start.state.memory := by rw [ct3.2.1, cm3]
  have cr4 := run_of_parentNext ce4 cc4 (n := .plain (.swap 4)) (by rw [cp4]; exact to_3072)
  have ct4 := step_swap (y := dst) ch4 rfl cr4
  have ch5 : c5.start.state.stack = dst :: len :: Bytes.toU256 [0x1f] :: off :: len :: Bytes.toU256 [0x20] :: ra :: R := ct4.1
  have cm5 : c5.start.state.memory = c0.start.state.memory := by rw [ct4.2.1, cm4]
  have cr5 := run_of_parentNext ce5 cc5 (n := .plain (.swap 3)) (by rw [cp5]; exact to_3073)
  have ct5 := step_swap (y := len) ch5 rfl cr5
  have ch6 : c6.start.state.stack = len :: len :: Bytes.toU256 [0x1f] :: off :: dst :: Bytes.toU256 [0x20] :: ra :: R := ct5.1
  have cm6 : c6.start.state.memory = c0.start.state.memory := by rw [ct5.2.1, cm5]
  have cr6 := run_of_parentNext ce6 cc6 (n := .push [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide)) (by rw [cp6]; exact to_3074)
  have ct6 := step_push cr6
  have ch7 : c7.start.state.stack = notMask31W :: len :: len :: Bytes.toU256 [0x1f] :: off :: dst :: Bytes.toU256 [0x20] :: ra :: R := by rw [ct6.1, ch6]
  have cm7 : c7.start.state.memory = c0.start.state.memory := by rw [ct6.2.1, cm6]
  have cr7 := run_of_parentNext ce7 cc7 (n := .plain (.swap 3)) (by rw [cp7]; exact to_3095)
  have ct7 := step_swap (y := off) ch7 rfl cr7
  have ch8 : c8.start.state.stack = off :: len :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := ct7.1
  have cm8 : c8.start.state.memory = c0.start.state.memory := by rw [ct7.2.1, cm7]
  have cr8 := run_of_parentNext ce8 cc8 (n := .plain (.dup 1)) (by rw [cp8]; exact to_3096)
  have ct8 := step_dup (by rw [ch8]; rfl) cr8
  have ch9 : c9.start.state.stack = len :: off :: len :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := by rw [ct8.1, ch8]
  have cm9 : c9.start.state.memory = c0.start.state.memory := by rw [ct8.2.1, cm8]
  have cr9 := run_of_parentNext ce9 cc9 (n := .plain (.dup 6)) (by rw [cp9]; exact to_3097)
  have ct9 := step_dup (by rw [ch9]; rfl) cr9
  have ch10 : c10.start.state.stack = dst :: len :: off :: len :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := by rw [ct9.1, ch9]
  have cm10 : c10.start.state.memory = c0.start.state.memory := by rw [ct9.2.1, cm9]
  have cr10 := run_of_parentNext ce10 cc10 (n := .plain .mstore) (by rw [cp10]; exact to_3098)
  have ct10 := step_mstore ch10 cr10
  have ch11 : c11.start.state.stack = off :: len :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := ct10.1
  have cm11 : c11.start.state.memory = ((c0.start.state.memory).write (dst).toNat (len).toBytes) := by rw [ct10.2.1, cm10]
  have cr11 := run_of_parentNext ce11 cc11 (n := .plain (.dup 6)) (by rw [cp11]; exact to_3099)
  have ct11 := step_dup (by rw [ch11]; rfl) cr11
  have ch12 : c12.start.state.stack = Bytes.toU256 [0x20] :: off :: len :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := by rw [ct11.1, ch11]
  have cm12 : c12.start.state.memory = ((c0.start.state.memory).write (dst).toNat (len).toBytes) := by rw [ct11.2.1, cm11]
  have cr12 := run_of_parentNext ce12 cc12 (n := .plain (.dup 6)) (by rw [cp12]; exact to_309a)
  have ct12 := step_dup (by rw [ch12]; rfl) cr12
  have ch13 : c13.start.state.stack = dst :: Bytes.toU256 [0x20] :: off :: len :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := by rw [ct12.1, ch12]
  have cm13 : c13.start.state.memory = ((c0.start.state.memory).write (dst).toNat (len).toBytes) := by rw [ct12.2.1, cm12]
  have cr13 := run_of_parentNext ce13 cc13 (n := .plain .add) (by rw [cp13]; exact to_309b)
  have ct13 := step_binary (op := .add) rfl ch13 cr13
  have ch14 : c14.start.state.stack = (dst + Bytes.toU256 [0x20]) :: off :: len :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := ct13.1
  have cm14 : c14.start.state.memory = ((c0.start.state.memory).write (dst).toNat (len).toBytes) := by rw [ct13.2.1, cm13]
  have cr14 := run_of_parentNext ce14 cc14 (n := .plain .calldatacopy) (by rw [cp14]; exact to_309c)
  have ct14 := step_calldatacopy ch14 cr14
  have ch15 : c15.start.state.stack = len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := ct14.1
  have cm15 : c15.start.state.memory = ((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0)) := by rw [ct14.2.1, cm14, spine_context_of_mem cs14]
  have cr15 := run_of_parentNext ce15 cc15 (n := .push [] (by decide)) (by rw [cp15]; exact to_309d)
  have ct15 := step_push cr15
  have ch16 : c16.start.state.stack = Bytes.toU256 [] :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := by rw [ct15.1, ch15]
  have cm16 : c16.start.state.memory = ((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0)) := by rw [ct15.2.1, cm15]
  have cr16 := run_of_parentNext ce16 cc16 (n := .plain (.dup 5)) (by rw [cp16]; exact to_309e)
  have ct16 := step_dup (by rw [ch16]; rfl) cr16
  have ch17 : c17.start.state.stack = Bytes.toU256 [0x20] :: Bytes.toU256 [] :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := by rw [ct16.1, ch16]
  have cm17 : c17.start.state.memory = ((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0)) := by rw [ct16.2.1, cm16]
  have cr17 := run_of_parentNext ce17 cc17 (n := .plain (.dup 2)) (by rw [cp17]; exact to_309f)
  have ct17 := step_dup (by rw [ch17]; rfl) cr17
  have ch18 : c18.start.state.stack = len :: Bytes.toU256 [0x20] :: Bytes.toU256 [] :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := by rw [ct17.1, ch17]
  have cm18 : c18.start.state.memory = ((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0)) := by rw [ct17.2.1, cm17]
  have cr18 := run_of_parentNext ce18 cc18 (n := .plain (.dup 6)) (by rw [cp18]; exact to_30a0)
  have ct18 := step_dup (by rw [ch18]; rfl) cr18
  have ch19 : c19.start.state.stack = dst :: len :: Bytes.toU256 [0x20] :: Bytes.toU256 [] :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := by rw [ct18.1, ch18]
  have cm19 : c19.start.state.memory = ((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0)) := by rw [ct18.2.1, cm18]
  have cr19 := run_of_parentNext ce19 cc19 (n := .plain .add) (by rw [cp19]; exact to_30a1)
  have ct19 := step_binary (op := .add) rfl ch19 cr19
  have ch20 : c20.start.state.stack = (dst + len) :: Bytes.toU256 [0x20] :: Bytes.toU256 [] :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := ct19.1
  have cm20 : c20.start.state.memory = ((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0)) := by rw [ct19.2.1, cm19]
  have cr20 := run_of_parentNext ce20 cc20 (n := .plain .add) (by rw [cp20]; exact to_30a2)
  have ct20 := step_binary (op := .add) rfl ch20 cr20
  have ch21 : c21.start.state.stack = ((dst + len) + Bytes.toU256 [0x20]) :: Bytes.toU256 [] :: len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := ct20.1
  have cm21 : c21.start.state.memory = ((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0)) := by rw [ct20.2.1, cm20]
  have cr21 := run_of_parentNext ce21 cc21 (n := .plain .mstore) (by rw [cp21]; exact to_30a3)
  have ct21 := step_mstore ch21 cr21
  have ch22 : c22.start.state.stack = len :: Bytes.toU256 [0x1f] :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := ct21.1
  have cm22 : c22.start.state.memory = ((((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0))).write (((dst + len) + Bytes.toU256 [0x20])).toNat (Bytes.toU256 []).toBytes) := by rw [ct21.2.1, cm21]
  have cr22 := run_of_parentNext ce22 cc22 (n := .plain .add) (by rw [cp22]; exact to_30a4)
  have ct22 := step_binary (op := .add) rfl ch22 cr22
  have ch23 : c23.start.state.stack = (len + Bytes.toU256 [0x1f]) :: notMask31W :: dst :: Bytes.toU256 [0x20] :: ra :: R := ct22.1
  have cm23 : c23.start.state.memory = ((((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0))).write (((dst + len) + Bytes.toU256 [0x20])).toNat (Bytes.toU256 []).toBytes) := by rw [ct22.2.1, cm22]
  have cr23 := run_of_parentNext ce23 cc23 (n := .plain .and) (by rw [cp23]; exact to_30a5)
  have ct23 := step_binary (op := .and) rfl ch23 cr23
  have ch24 : c24.start.state.stack = (U256.and (len + Bytes.toU256 [0x1f]) notMask31W) :: dst :: Bytes.toU256 [0x20] :: ra :: R := ct23.1
  have cm24 : c24.start.state.memory = ((((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0))).write (((dst + len) + Bytes.toU256 [0x20])).toNat (Bytes.toU256 []).toBytes) := by rw [ct23.2.1, cm23]
  have cr24 := run_of_parentNext ce24 cc24 (n := .plain .add) (by rw [cp24]; exact to_30a6)
  have ct24 := step_binary (op := .add) rfl ch24 cr24
  have ch25 : c25.start.state.stack = ((U256.and (len + Bytes.toU256 [0x1f]) notMask31W) + dst) :: Bytes.toU256 [0x20] :: ra :: R := ct24.1
  have cm25 : c25.start.state.memory = ((((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0))).write (((dst + len) + Bytes.toU256 [0x20])).toNat (Bytes.toU256 []).toBytes) := by rw [ct24.2.1, cm24]
  have cr25 := run_of_parentNext ce25 cc25 (n := .plain .add) (by rw [cp25]; exact to_30a7)
  have ct25 := step_binary (op := .add) rfl ch25 cr25
  have ch26 : c26.start.state.stack = (((U256.and (len + Bytes.toU256 [0x1f]) notMask31W) + dst) + Bytes.toU256 [0x20]) :: ra :: R := ct25.1
  have cm26 : c26.start.state.memory = ((((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0))).write (((dst + len) + Bytes.toU256 [0x20])).toNat (Bytes.toU256 []).toBytes) := by rw [ct25.2.1, cm25]
  have cr26 := run_of_parentNext ce26 cc26 (n := .plain (.swap 0)) (by rw [cp26]; exact to_30a8)
  have ct26 := step_swap (y := ra) ch26 rfl cr26
  have ch27 : y.start.state.stack = ra :: (((U256.and (len + Bytes.toU256 [0x1f]) notMask31W) + dst) + Bytes.toU256 [0x20]) :: R := ct26.1
  have cm27 : y.start.state.memory = ((((((c0.start.state.memory).write (dst).toNat (len).toBytes)).write ((dst + Bytes.toU256 [0x20])).toNat (F.start.context.calldata.sliceD (off).toNat (len).toNat 0))).write (((dst + len) + Bytes.toU256 [0x20])).toNat (Bytes.toU256 []).toBytes) := by rw [ct26.2.1, cm26]
  exact ⟨ch27, cm27, c15, cs15, cm15⟩

/-- **The call** (`0x2345`..`0x234b`): the input runs from the free pointer to the returned end. -/
theorem unlock_segA {F x : Frame.Run.Node}
    (hcode : F.start.context.code = Blanc.V4.managerCode) (hpc : F.start.pc = 0)
    (hx : x ∈ Frame.Run.spine F.run) (hp : x.start.pc = 0x234b) :
    ∃ z ∈ Frame.Run.spine F.run, z.start.pc = 0x2345 ∧ ∀ (ee X1 X2 X3 : U256) (R : List U256),
      z.start.state.stack = ee :: X1 :: X2 :: X3 :: R →
      (∃ g, x.start.state.stack = g :: F.start.context.caller.toU256 :: X3 :: X2 :: (ee - X1) :: X2 :: X3 :: R) ∧
      x.start.state.memory = z.start.state.memory := by
  obtain ⟨a5, as5, ae5, ap5, ac5⟩ := spine_backT code_predUnlock hcode hpc hx hp (by decide) tb_234b
  obtain ⟨a4, as4, ae4, ap4, ac4⟩ := spine_backT code_predUnlock hcode hpc as5 ap5 (by decide) tb_234a
  obtain ⟨a3, as3, ae3, ap3, ac3⟩ := spine_backT code_predUnlock hcode hpc as4 ap4 (by decide) tb_2349
  obtain ⟨a2, as2, ae2, ap2, ac2⟩ := spine_backT code_predUnlock hcode hpc as3 ap3 (by decide) tb_2348
  obtain ⟨a1, as1, ae1, ap1, ac1⟩ := spine_backT code_predUnlock hcode hpc as2 ap2 (by decide) tb_2347
  obtain ⟨a0, as0, ae0, ap0, ac0⟩ := spine_backT code_predUnlock hcode hpc as1 ap1 (by decide) tb_2346
  refine ⟨a0, as0, ap0, ?_⟩
  intro ee X1 X2 X3 R ah0
  have am0 : a0.start.state.memory = a0.start.state.memory := rfl
  obtain ⟨jr0, jh0, jp0, js0⟩ := parentNext_jumpOp (by rw [ac0, ap0]; exact op_2345) ae0
  have ah1 : a1.start.state.stack = ee :: X1 :: X2 :: X3 :: R := by
    rw [← js0, (jumpdest_run jh0).2.2.stack_eq, ah0]
  have am1 : a1.start.state.memory = a0.start.state.memory := by rw [← js0, (jumpdest_run jh0).2.2.memory_eq, am0]
  have ar1 := run_of_parentNext ae1 ac1 (n := .plain .sub) (by rw [ap1]; exact to_2346)
  have at1 := step_binary (op := .sub) rfl ah1 ar1
  have ah2 : a2.start.state.stack = (ee - X1) :: X2 :: X3 :: R := at1.1
  have am2 : a2.start.state.memory = a0.start.state.memory := by rw [at1.2.1, am1]
  have ar2 := run_of_parentNext ae2 ac2 (n := .plain (.dup 1)) (by rw [ap2]; exact to_2347)
  have at2 := step_dup (by rw [ah2]; rfl) ar2
  have ah3 : a3.start.state.stack = X2 :: (ee - X1) :: X2 :: X3 :: R := by rw [at2.1, ah2]
  have am3 : a3.start.state.memory = a0.start.state.memory := by rw [at2.2.1, am2]
  have ar3 := run_of_parentNext ae3 ac3 (n := .plain (.dup 3)) (by rw [ap3]; exact to_2348)
  have at3 := step_dup (by rw [ah3]; rfl) ar3
  have ah4 : a4.start.state.stack = X3 :: X2 :: (ee - X1) :: X2 :: X3 :: R := by rw [at3.1, ah3]
  have am4 : a4.start.state.memory = a0.start.state.memory := by rw [at3.2.1, am3]
  have ar4 := run_of_parentNext ae4 ac4 (n := .plain .caller) (by rw [ap4]; exact to_2349)
  have at4 := step_caller ar4
  have ah5 : a5.start.state.stack = F.start.context.caller.toU256 :: X3 :: X2 :: (ee - X1) :: X2 :: X3 :: R := by rw [at4.1, ah4, spine_context_of_mem as4]
  have am5 : a5.start.state.memory = a0.start.state.memory := by rw [at4.2.1, am4]
  have ar5 := run_of_parentNext ae5 ac5 (n := .plain .gas) (by rw [ap5]; exact to_234a)
  have at5 := step_gas ar5
  have ah6 := at5.1
  rw [ah5] at ah6
  have am6 : x.start.state.memory = a0.start.state.memory := by rw [at5.2.1, am5]
  exact ⟨⟨_, ah6⟩, am6⟩

end Blanc.Lift.UniswapV4.PoolManager
