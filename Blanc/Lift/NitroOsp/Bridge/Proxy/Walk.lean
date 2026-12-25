import Blanc.Lift.AddressMask
import Blanc.Lift.GasWalkFinish
import Blanc.Lift.StepFacts
import Blanc.Lift.WordBits
import Blanc.Lift.NitroOsp.Bridge.Proxy.Lift
import Blanc.Lift.NitroOsp.Bridge.Storage

/-!
# The Bridge proxy, from the call of a getter to its `DELEGATECALL`
-/

namespace Blanc.Lift.NitroOsp.Bridge.Proxy

open Jaune Blanc.Lift
open Blanc.Nitro (Inbox)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

theorem nextAt_trie {pc : Nat} {n : NextOp}
    (h : nextAtD (getOpT 12 codeTrie.bytes) pc n = true) : nextAt code pc n = true :=
  nextAt_of_agree (getOpT_eq codeTrie) h

theorem jumpAt_trie {pc : Nat} {j : JumpOp}
    (h : jumpAtD (getOpT 12 codeTrie.bytes) pc j = true) : jumpAt code pc j = true :=
  jumpAt_of_agree (getOpT_eq codeTrie) h

/-- The free-memory pointer Solidity writes first. -/
def mem0 : Memory := Memory.empty.write (U256.toNat 0x40) (U256.toBytes 0x80)

/-- The memory with the call data copied over its first two words. -/
def request (ctx : CallContext) : Memory :=
  mem0.write (U256.toNat 0) (ctx.calldata.sliceD (U256.toNat 0) (U256.toNat 0x24) 0)

theorem mask_word (w : U256) :
    U256.and 0xffffffffffffffffffffffffffffffffffffffff w = w.toAddress.toU256 :=
  (WordBits.U256.and_comm _ _).trans (mask160_eq_toAddress_toU256 w)

theorem mask_address (a : Address) :
    U256.and 0xffffffffffffffffffffffffffffffffffffffff a.toU256 = a.toU256 :=
  (WordBits.U256.and_comm _ _).trans (Blanc.Lift.Address.toU256_and_mask160 a)

/-- The free-memory pointer, the length check, and the selector. -/
theorem start {i : Inbox} {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (size : ctx.calldata.length = 36)
    (sel : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0) 32 0) >>> (0xe0 : U256).toNat =
      getterSelector i) (L : Lose P 4678 G)
    (h : Sh W s [] Memory.empty G 0)
    (k : ∀ s', Sh W s' [(getterSelector i)] mem0 G 51 → Reach ⟨0x13, ctx, s'⟩ P) :
    Reach ⟨0x0, ctx, s⟩ P := by
  pay_push 0x0 [128] 0x80 3
  pay_push 0x2 [64] 0x40 6
  pay_mstore 0x4 12 (by decide +kernel) 18
  pay_push 0x5 [4] 4 21
  pay_calldatasize 0x7 0x24 (by rw [size]; decide +kernel) 23
  pay_bin 0x8 .lt 0 (by decide +kernel) 26
  pay_push 0x9 [0, 78] 0x4e 29
  pay_fall 0xc 39
  pay_push 0xd [0] 0 42
  pay_calldataload 0xf (Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0) 32 0)) rfl 45
  pay_push 0x10 [224] 0xe0 48
  pay_shr 0x12 (getterSelector i) sel 51
  exact k _ h

/-- A getter of the implementation is none of the five functions of the proxy itself. -/
theorem dispatch {i : Inbox} {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (L : Lose P 4678 G)
    (h : Sh W s [(getterSelector i)] mem0 G 51)
    (k : ∀ s', Sh W s' [0x5b, (getterSelector i)] mem0 G 187 → Reach ⟨0xfe, ctx, s'⟩ P) :
    Reach ⟨0x13, ctx, s⟩ P := by
  pay_dup 0x13 0 (getterSelector i) 54
  pay_push 0x14 [54, 89, 207, 230] 0x3659cfe6 57
  pay_bin 0x19 .eq 0 (by cases i <;> decide +kernel) 60
  pay_push 0x1a [0, 101] 0x65 63
  pay_fall 0x1d 73
  pay_dup 0x1e 0 (getterSelector i) 76
  pay_push 0x1f [79, 30, 242, 134] 0x4f1ef286 79
  pay_bin 0x24 .eq 0 (by cases i <;> decide +kernel) 82
  pay_push 0x25 [0, 133] 0x85 85
  pay_fall 0x28 95
  pay_dup 0x29 0 (getterSelector i) 98
  pay_push 0x2a [92, 96, 218, 27] 0x5c60da1b 101
  pay_bin 0x2f .eq 0 (by cases i <;> decide +kernel) 104
  pay_push 0x30 [0, 152] 0x98 107
  pay_fall 0x33 117
  pay_dup 0x34 0 (getterSelector i) 120
  pay_push 0x35 [143, 40, 57, 112] 0x8f283970 123
  pay_bin 0x3a .eq 0 (by cases i <;> decide +kernel) 126
  pay_push 0x3b [0, 201] 0xc9 129
  pay_fall 0x3e 139
  pay_dup 0x3f 0 (getterSelector i) 142
  pay_push 0x40 [248, 81, 164, 64] 0xf851a440 145
  pay_bin 0x45 .eq 0 (by cases i <;> decide +kernel) 148
  pay_push 0x46 [0, 233] 0xe9 151
  pay_fall 0x49 161
  pay_push 0x4a [0, 93] 0x5d 164
  pay_jump 0x4d 0x5d 172
  pay_dest 0x5d 173
  pay_push 0x5e [0, 91] 0x5b 176
  pay_push 0x61 [0, 254] 0xfe 179
  pay_jump 0x64 0xfe 187
  exact k _ h

/-- The fallback reads the admin and compares the caller with it. -/
theorem readAdmin {i : Inbox} {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (L : Lose P 4678 G)
    (h : Sh W s [0x5b, (getterSelector i)] mem0 G 187)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Lose P 4678 G' →
      Sh W s' [ctx.caller.toU256, (admin W ctx.recipient).toU256, 0x106, 0x5b, (getterSelector i)] mem0 G' 2398 → Reach ⟨0x2b7, ctx, s'⟩ P) :
    Reach ⟨0xfe, ctx, s⟩ P := by
  pay_dest 0xfe 188
  pay_push 0xff [1, 6] 0x106 191
  pay_push 0x102 [2, 155] 0x29b 194
  pay_jump 0x105 0x29b 202
  pay_dest 0x29b 203
  pay_push 0x29c [2, 163] 0x2a3 206
  pay_push 0x29f [3, 104] 0x368 209
  pay_jump 0x2a2 0x368 217
  pay_dest 0x368 218
  pay_push 0x369 [0] 0 221
  pay_push 0x36b [181, 49, 39, 104, 74, 86, 139, 49, 115, 174, 19, 185, 248, 166, 1, 110, 36, 62,
    99, 182, 232, 238, 17, 120, 214, 167, 23, 133, 11, 93, 97, 3]
    0xb53127684a568b3173ae13b9f8a6016e243e63b6e8ee1178d6a717850b5d6103 224
  pay_dest 0x38c 225
  pay_sload 0x38d 2325
  pay_push 0x38e [1] 1 2328
  pay_push 0x390 [1] 1 2331
  pay_push 0x392 [160] 0xa0 2334
  pay_shl 0x394 0x10000000000000000000000000000000000000000 (by decide +kernel) 2337
  pay_bin 0x395 .sub 0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 2340
  pay_bin 0x396 .and (admin W ctx.recipient).toU256 (mask_word _) 2343
  pay_swap 0x397 1 [0x2a3, 0, (admin W ctx.recipient).toU256, 0x106, 0x5b, (getterSelector i)]
    2346
  pay_swap 0x398 0 [0, 0x2a3, (admin W ctx.recipient).toU256, 0x106, 0x5b, (getterSelector i)]
    2349
  pay_pop 0x399 2351
  pay_jump 0x39a 0x2a3 2359
  pay_dest 0x2a3 2360
  pay_push 0x2a4 [1] 1 2363
  pay_push 0x2a6 [1] 1 2366
  pay_push 0x2a8 [160] 0xa0 2369
  pay_shl 0x2aa 0x10000000000000000000000000000000000000000 (by decide +kernel) 2372
  pay_bin 0x2ab .sub 0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 2375
  pay_bin 0x2ac .and (admin W ctx.recipient).toU256 (mask_address _) 2378
  pay_caller 0x2ad 2380
  pay_push 0x2ae [1] 1 2383
  pay_push 0x2b0 [1] 1 2386
  pay_push 0x2b2 [160] 0xa0 2389
  pay_shl 0x2b4 0x10000000000000000000000000000000000000000 (by decide +kernel) 2392
  pay_bin 0x2b5 .sub 0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 2395
  pay_bin 0x2b6 .and ctx.caller.toU256 (mask_address _) 2398
  exact k _ _ lo hi L h

/-- Another caller than the admin gets to the implementation. -/
theorem readImplementation {i : Inbox} {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (L : Lose P 4678 G)
    (h : Sh W s [0, 0x106, 0x5b, (getterSelector i)] mem0 G 2401)
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Lose P 4678 G' →
      Sh W s' [(implementation W ctx.recipient).toU256, 0, 0x111, 0x116, 0x5b, (getterSelector i)] mem0 G' 4615 → Reach ⟨0x1fb, ctx, s'⟩ P) :
    Reach ⟨0x2b8, ctx, s⟩ P := by
  pay_un 0x2b8 .iszero 1 (by decide +kernel) 2404
  pay_push 0x2b9 [1, 22] 0x116 2407
  pay_taken 0x2bc 0x116 (by decide) 2417
  pay_dest 0x116 2418
  pay_jump 0x117 0x106 2426
  pay_dest 0x106 2427
  pay_push 0x107 [1, 22] 0x116 2430
  pay_push 0x10a [1, 17] 0x111 2433
  pay_push 0x10d [3, 58] 0x33a 2436
  pay_jump 0x110 0x33a 2444
  pay_dest 0x33a 2445
  pay_push 0x33b [0] 0 2448
  pay_push 0x33d [1, 251] 0x1fb 2451
  pay_push 0x340 [4, 245] 0x4f5 2454
  pay_jump 0x343 0x4f5 2462
  pay_dest 0x4f5 2463
  pay_push 0x4f6 [0] 0 2466
  pay_push 0x4f8 [54, 8, 148, 161, 59, 161, 163, 33, 6, 103, 200, 40, 73, 45, 185, 141, 202, 62,
    32, 118, 204, 55, 53, 169, 32, 163, 202, 80, 93, 56, 43, 188]
    0x360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc 2469
  pay_push 0x519 [3, 140] 0x38c 2472
  pay_jump 0x51c 0x38c 2480
  pay_dest 0x38c 2481
  pay_sload 0x38d 4581
  pay_push 0x38e [1] 1 4584
  pay_push 0x390 [1] 1 4587
  pay_push 0x392 [160] 0xa0 4590
  pay_shl 0x394 0x10000000000000000000000000000000000000000 (by decide +kernel) 4593
  pay_bin 0x395 .sub 0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 4596
  pay_bin 0x396 .and (implementation W ctx.recipient).toU256 (mask_word _) 4599
  pay_swap 0x397 1 [0x1fb, 0, (implementation W ctx.recipient).toU256, 0, 0x111, 0x116, 0x5b,
    (getterSelector i)] 4602
  pay_swap 0x398 0 [0, 0x1fb, (implementation W ctx.recipient).toU256, 0, 0x111, 0x116, 0x5b,
    (getterSelector i)] 4605
  pay_pop 0x399 4607
  pay_jump 0x39a 0x1fb 4615
  exact k _ _ lo hi L h

/-- The call data is copied and handed on. -/
theorem toCall {i : Inbox} {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : WalkRules ctx.block.fork) (size : ctx.calldata.length = 36)
    (L : Lose P 4678 G)
    (h : Sh W s [(implementation W ctx.recipient).toU256, 0, 0x111, 0x116, 0x5b, (getterSelector i)] mem0 G 4615)
    (k : ∀ s', Sh W s' [(G - 4678).toU256, (implementation W ctx.recipient).toU256, 0, 0x24, 0, 0, (implementation W ctx.recipient).toU256, 0x116, 0x5b, (getterSelector i)] (request ctx) G 4678 → Reach ⟨0x352, ctx, s'⟩ P) :
    Reach ⟨0x1fb, ctx, s⟩ P := by
  pay_dest 0x1fb 4616
  pay_swap 0x1fc 0 [0, (implementation W ctx.recipient).toU256, 0x111, 0x116, 0x5b,
    (getterSelector i)] 4619
  pay_pop 0x1fd 4621
  pay_swap 0x1fe 0 [0x111, (implementation W ctx.recipient).toU256, 0x116, 0x5b, (getterSelector
    i)] 4624
  pay_jump 0x1ff 0x111 4632
  pay_dest 0x111 4633
  pay_push 0x112 [3, 68] 0x344 4636
  pay_jump 0x115 0x344 4644
  pay_dest 0x344 4645
  pay_calldatasize 0x345 0x24 (by rw [size]; decide +kernel) 4647
  pay_push 0x346 [0] 0 4650
  pay_dup 0x348 0 0 4653
  pay_calldatacopy 0x349 9 (by decide +kernel) 4662
  pay_push 0x34a [0] 0 4665
  pay_dup 0x34c 0 0 4668
  pay_calldatasize 0x34d 0x24 (by rw [size]; decide +kernel) 4670
  pay_push 0x34e [0] 0 4673
  pay_dup 0x350 4 (implementation W ctx.recipient).toU256 4676
  pay_gas 0x351 4678
  exact k _ h

end Blanc.Lift.NitroOsp.Bridge.Proxy
