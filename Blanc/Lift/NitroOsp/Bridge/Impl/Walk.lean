import Blanc.Lift.GasWalkFinish
import Blanc.Lift.NitroOsp.Bridge.Impl.Lift
import Blanc.Lift.NitroOsp.Bridge.Storage

/-!
# The two getters of the Bridge's implementation
-/

namespace Blanc.Lift.NitroOsp.Bridge.Impl

open Jaune Blanc.Lift
open Blanc.Nitro (Inbox)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

theorem nextAt_trie {pc : Nat} {n : NextOp}
    (h : nextAtD (getOpT 13 codeTrie.bytes) pc n = true) : nextAt code pc n = true :=
  nextAt_of_agree (getOpT_eq codeTrie) h

theorem jumpAt_trie {pc : Nat} {j : JumpOp}
    (h : jumpAtD (getOpT 13 codeTrie.bytes) pc j = true) : jumpAt code pc j = true :=
  jumpAt_of_agree (getOpT_eq codeTrie) h

/-- The free-memory pointer Solidity writes first. -/
def mem0 : Memory := Memory.empty.write (U256.toNat 0x40) (U256.toBytes 0x80)

/-- The memory with the slot of the array in its first word. -/
def mem1 (i : Inbox) : Memory := mem0.write (U256.toNat 0) (arraySlot i).toBytes

/-- The memory with the reply at the free-memory pointer. -/
def mem2 (i : Inbox) (w : U256) : Memory := (mem1 i).write (U256.toNat 0x80) w.toBytes

theorem mem1_slot (i : Inbox) :
    keccakBytes (Array.sliceD (mem1 i).data (U256.toNat 0) (U256.toNat 0x20) 0) = arrayBase i := by
  rw [← read_fst]
  exact congrArg keccakBytes (Memory.read_write_exact mem0 _ (arraySlot i).toBytes)

theorem mem1_size (i : Inbox) : (mem1 i).size = 96 := by cases i <;> decide +kernel

theorem mem2_size (i : Inbox) (w : U256) : (mem2 i w).size = 160 :=
  (size_mstore (mem1_size i) (by decide) _ w).trans (by decide)

theorem mem2_load (i : Inbox) (w : U256) :
    memorySizeAfterAccess (mem2 i w).size (U256.toNat 0x40) 32 = (mem2 i w).size := by
  rw [mem2_size]
  decide

theorem mem2_pointer (i : Inbox) (w : U256) :
    Bytes.toU256 (Array.sliceD (mem2 i w).data (U256.toNat 0x40) 32 0) = 0x80 := by
  rw [← read_fst, mem2, read_write_ne _ _ _ _ _ (.inr (by decide))]
  cases i <;> decide +kernel

/-- The dispatcher finds `delayedInboxAccs`. -/
theorem delayedDispatch {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (size : ctx.calldata.length = 36)
    (sel : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0) 32 0) >>> (0xe0 : U256).toNat =
      0xd5719dc2)
    (L : Lose P 4633 G)
    (h : Sh W s [] Memory.empty G 0)
    (k : ∀ s', Sh W s' [0xd5719dc2] mem0 G 141 → Reach ⟨0x418, ctx, s'⟩ P) :
    Reach ⟨0x0, ctx, s⟩ P := by
  pay_push 0x0 [128] 0x80 3
  pay_push 0x2 [64] 0x40 6
  pay_mstore 0x4 12 (by decide +kernel) 18
  pay_push 0x5 [4] 4 21
  pay_calldatasize 0x7 0x24 (by rw [size]; decide +kernel) 23
  pay_bin 0x8 .lt 0 (by decide +kernel) 26
  pay_push 0x9 [1, 127] 0x17f 29
  pay_fall 0xc 39
  pay_push 0xd [0] 0 42
  pay_calldataload 0xf (Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0) 32 0)) rfl 45
  pay_push 0x10 [224] 0xe0 48
  pay_shr 0x12 0xd5719dc2 sel 51
  pay_dup 0x13 0 0xd5719dc2 54
  pay_push 0x14 [158, 93, 76, 73] 0x9e5d4c49 57
  pay_bin 0x19 .gt 0 (by decide +kernel) 60
  pay_push 0x1a [0, 214] 0xd6 63
  pay_fall 0x1d 73
  pay_dup 0x1e 0 0xd5719dc2 76
  pay_push 0x1f [213, 113, 157, 194] 0xd5719dc2 79
  pay_bin 0x24 .gt 0 (by decide +kernel) 82
  pay_push 0x25 [0, 127] 0x7f 85
  pay_fall 0x28 95
  pay_dup 0x29 0 0xd5719dc2 98
  pay_push 0x2a [236, 160, 103, 173] 0xeca067ad 101
  pay_bin 0x2f .gt 1 (by decide +kernel) 104
  pay_push 0x30 [0, 89] 0x59 107
  pay_taken 0x33 0x59 (by decide) 117
  pay_dest 0x59 118
  pay_dup 0x5a 0 0xd5719dc2 121
  pay_push 0x5b [213, 113, 157, 194] 0xd5719dc2 124
  pay_bin 0x60 .eq 1 (by decide +kernel) 127
  pay_push 0x61 [4, 23] 0x417 130
  pay_taken 0x64 0x417 (by decide) 140
  pay_dest 0x417 141
  exact k _ h

/-- No value came with the call: the index is decoded and the length of the array is read. -/
theorem delayedCount {x : U256} {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (size : ctx.calldata.length = 36)
    (arg : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 4) 32 0) = x)
    (value : ctx.value = 0) (L : Lose P 4633 G)
    (h : Sh W s [0xd5719dc2] mem0 G 141)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Lose P 4633 G' →
      Sh W s' [x, (recordCount W ctx.recipient .delayed), x, 6, x, 0x195, 0xd5719dc2] mem0 G' 2369 →
        Reach ⟨0x146d, ctx, s'⟩ P) :
    Reach ⟨0x418, ctx, s⟩ P := by
  pay_callvalue 0x418 143; replace h := h.top_eq value
  pay_dup 0x419 0 0 146
  pay_un 0x41a .iszero 1 (by decide +kernel) 149
  pay_push 0x41b [4, 35] 0x423 152
  pay_taken 0x41e 0x423 (by decide) 162
  pay_dest 0x423 163
  pay_pop 0x424 165
  pay_push 0x425 [1, 149] 0x195 168
  pay_push 0x428 [4, 50] 0x432 171
  pay_calldatasize 0x42b 0x24 (by rw [size]; decide +kernel) 173
  pay_push 0x42c [4] 4 176
  pay_push 0x42e [23, 235] 0x17eb 179
  pay_jump 0x431 0x17eb 187
  pay_dest 0x17eb 188
  pay_push 0x17ec [0] 0 191
  pay_push 0x17ee [32] 0x20 194
  pay_dup 0x17f0 2 4 197
  pay_dup 0x17f1 4 0x24 200
  pay_bin 0x17f2 .sub 0x20 (by decide +kernel) 203
  pay_bin 0x17f3 .slt 0 (by decide +kernel) 206
  pay_un 0x17f4 .iszero 1 (by decide +kernel) 209
  pay_push 0x17f5 [23, 253] 0x17fd 212
  pay_taken 0x17f8 0x17fd (by decide) 222
  pay_dest 0x17fd 223
  pay_pop 0x17fe 225
  pay_calldataload 0x17ff x arg 228
  pay_swap 0x1800 1 [0x432, 0x24, x, 0x195, 0xd5719dc2] 231
  pay_swap 0x1801 0 [0x24, 0x432, x, 0x195, 0xd5719dc2] 234
  pay_pop 0x1802 236
  pay_jump 0x1803 0x432 244
  pay_dest 0x432 245
  pay_push 0x433 [20, 102] 0x1466 248
  pay_jump 0x436 0x1466 256
  pay_dest 0x1466 257
  pay_push 0x1467 [6] 6 260
  pay_dup 0x1469 1 x 263
  pay_dup 0x146a 1 6 266
  pay_sload 0x146b 2366
  pay_dup 0x146c 1 x 2369
  exact k _ _ lo hi L h

/-- The dispatcher finds `sequencerInboxAccs`. -/
theorem sequencerDispatch {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (size : ctx.calldata.length = 36)
    (sel : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0) 32 0) >>> (0xe0 : U256).toNat =
      0x16bf5579)
    (L : Lose P 4633 G)
    (h : Sh W s [] Memory.empty G 0)
    (k : ∀ s', Sh W s' [0x16bf5579] mem0 G 165 → Reach ⟨0x1a9, ctx, s'⟩ P) :
    Reach ⟨0x0, ctx, s⟩ P := by
  pay_push 0x0 [128] 0x80 3
  pay_push 0x2 [64] 0x40 6
  pay_mstore 0x4 12 (by decide +kernel) 18
  pay_push 0x5 [4] 4 21
  pay_calldatasize 0x7 0x24 (by rw [size]; decide +kernel) 23
  pay_bin 0x8 .lt 0 (by decide +kernel) 26
  pay_push 0x9 [1, 127] 0x17f 29
  pay_fall 0xc 39
  pay_push 0xd [0] 0 42
  pay_calldataload 0xf (Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0) 32 0)) rfl 45
  pay_push 0x10 [224] 0xe0 48
  pay_shr 0x12 0x16bf5579 sel 51
  pay_dup 0x13 0 0x16bf5579 54
  pay_push 0x14 [158, 93, 76, 73] 0x9e5d4c49 57
  pay_bin 0x19 .gt 1 (by decide +kernel) 60
  pay_push 0x1a [0, 214] 0xd6 63
  pay_taken 0x1d 0xd6 (by decide) 73
  pay_dest 0xd6 74
  pay_dup 0xd7 0 0x16bf5579 77
  pay_push 0xd8 [95, 202, 74, 22] 0x5fca4a16 80
  pay_bin 0xdd .gt 1 (by decide +kernel) 83
  pay_push 0xde [1, 56] 0x138 86
  pay_taken 0xe1 0x138 (by decide) 96
  pay_dest 0x138 97
  pay_dup 0x139 0 0x16bf5579 100
  pay_push 0x13a [65, 59, 53, 189] 0x413b35bd 103
  pay_bin 0x13f .gt 1 (by decide +kernel) 106
  pay_push 0x140 [1, 105] 0x169 109
  pay_taken 0x143 0x169 (by decide) 119
  pay_dest 0x169 120
  pay_dup 0x16a 0 0x16bf5579 123
  pay_push 0x16b [132, 18, 12] 0x84120c 126
  pay_bin 0x16f .eq 0 (by decide +kernel) 129
  pay_push 0x170 [1, 132] 0x184 132
  pay_fall 0x173 142
  pay_dup 0x174 0 0x16bf5579 145
  pay_push 0x175 [22, 191, 85, 121] 0x16bf5579 148
  pay_bin 0x17a .eq 1 (by decide +kernel) 151
  pay_push 0x17b [1, 168] 0x1a8 154
  pay_taken 0x17e 0x1a8 (by decide) 164
  pay_dest 0x1a8 165
  exact k _ h

/-- No value came with the call: the index is decoded and the length of the array is read. -/
theorem sequencerCount {x : U256} {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (size : ctx.calldata.length = 36)
    (arg : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 4) 32 0) = x)
    (value : ctx.value = 0) (L : Lose P 4633 G)
    (h : Sh W s [0x16bf5579] mem0 G 165)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Lose P 4633 G' →
      Sh W s' [x, (recordCount W ctx.recipient .sequencer), x, 7, x, 0x195, 0x16bf5579] mem0
        G' 2393 →
        Reach ⟨0x4b3, ctx, s'⟩ P) :
    Reach ⟨0x1a9, ctx, s⟩ P := by
  pay_callvalue 0x1a9 167; replace h := h.top_eq value
  pay_dup 0x1aa 0 0 170
  pay_un 0x1ab .iszero 1 (by decide +kernel) 173
  pay_push 0x1ac [1, 180] 0x1b4 176
  pay_taken 0x1af 0x1b4 (by decide) 186
  pay_dest 0x1b4 187
  pay_pop 0x1b5 189
  pay_push 0x1b6 [1, 149] 0x195 192
  pay_push 0x1b9 [1, 195] 0x1c3 195
  pay_calldatasize 0x1bc 0x24 (by rw [size]; decide +kernel) 197
  pay_push 0x1bd [4] 4 200
  pay_push 0x1bf [23, 235] 0x17eb 203
  pay_jump 0x1c2 0x17eb 211
  pay_dest 0x17eb 212
  pay_push 0x17ec [0] 0 215
  pay_push 0x17ee [32] 0x20 218
  pay_dup 0x17f0 2 4 221
  pay_dup 0x17f1 4 0x24 224
  pay_bin 0x17f2 .sub 0x20 (by decide +kernel) 227
  pay_bin 0x17f3 .slt 0 (by decide +kernel) 230
  pay_un 0x17f4 .iszero 1 (by decide +kernel) 233
  pay_push 0x17f5 [23, 253] 0x17fd 236
  pay_taken 0x17f8 0x17fd (by decide) 246
  pay_dest 0x17fd 247
  pay_pop 0x17fe 249
  pay_calldataload 0x17ff x arg 252
  pay_swap 0x1800 1 [0x1c3, 0x24, x, 0x195, 0x16bf5579] 255
  pay_swap 0x1801 0 [0x24, 0x1c3, x, 0x195, 0x16bf5579] 258
  pay_pop 0x1802 260
  pay_jump 0x1803 0x1c3 268
  pay_dest 0x1c3 269
  pay_push 0x1c4 [4, 172] 0x4ac 272
  pay_jump 0x1c7 0x4ac 280
  pay_dest 0x4ac 281
  pay_push 0x4ad [7] 7 284
  pay_dup 0x4af 1 x 287
  pay_dup 0x4b0 1 7 290
  pay_sload 0x4b1 2390
  pay_dup 0x4b2 1 x 2393
  exact k _ _ lo hi L h

/-- The index is in the array: the element is read and written where the reply is. -/
theorem element {i : Inbox} {x : U256} {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (L : Lose P 4633 G)
    (h : Sh W s [x, (arraySlot i), x, 0x195, (getterSelector i)] mem0 G 2409)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Lose P 4633 G' →
      Sh W s' [0x80, 0x20, 0x195, (getterSelector i)]
        (mem2 i (recordAt W ctx.recipient i x)) G' 4633 →
        Reach ⟨0x1a7, ctx, s'⟩ P) :
    Reach ⟨0x4bc, ctx, s⟩ P := by
  pay_dest 0x4bc 2410
  pay_push 0x4bd [0] 0 2413
  pay_swap 0x4bf 1 [(arraySlot i), x, 0, x, 0x195, (getterSelector i)] 2416
  pay_dup 0x4c0 2 0 2419
  pay_mstore 0x4c1 3 (by decide +kernel) 2422
  pay_push 0x4c2 [32] 0x20 2425
  pay_swap 0x4c4 0 [x, 0x20, 0, x, 0x195, (getterSelector i)] 2428
  pay_swap 0x4c5 1 [0, 0x20, x, x, 0x195, (getterSelector i)] 2431
  pay_keccak 0x4c6 36 (by cases i <;> decide +kernel) (arrayBase i) (mem1_slot i) 2467
  pay_bin 0x4c7 .add (arrayBase i + x) rfl 2470
  pay_sload 0x4c8 4570
  pay_swap 0x4c9 0 [x, (recordAt W ctx.recipient i x), 0x195, (getterSelector i)] 4573
  pay_pop 0x4ca 4575
  pay_dup 0x4cb 1 0x195 4578
  pay_jump 0x4cc 0x195 4586
  pay_dest 0x195 4587
  pay_push 0x196 [64] 0x40 4590
  pay_mload 0x198 (by cases i <;> decide +kernel) 0x80 (by cases i <;> decide +kernel) 4593
  pay_swap 0x199 0 [(recordAt W ctx.recipient i x), 0x80, 0x195, (getterSelector i)] 4596
  pay_dup 0x19a 1 0x80 4599
  pay_mstore 0x19b 9 (by cases i <;> decide +kernel) 4608
  pay_push 0x19c [32] 0x20 4611
  pay_bin 0x19e .add 0xa0 (by decide +kernel) 4614
  pay_dest 0x19f 4615
  pay_push 0x1a0 [64] 0x40 4618
  pay_mload 0x1a2 (mem2_load i _) 0x80 (mem2_pointer i _) 4621
  pay_dup 0x1a3 0 0x80 4624
  pay_swap 0x1a4 1 [0xa0, 0x80, 0x80, 0x195, (getterSelector i)] 4627
  pay_bin 0x1a5 .sub 0x20 (by decide +kernel) 4630
  pay_swap 0x1a6 0 [0x80, 0x20, 0x195, (getterSelector i)] 4633
  exact k _ _ lo hi L h

end Blanc.Lift.NitroOsp.Bridge.Impl
