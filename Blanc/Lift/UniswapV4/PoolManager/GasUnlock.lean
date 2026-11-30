import Blanc.Lift.GasWalk
import Blanc.Lift.UniswapV4.PoolManager.CheckTrie

/-!
# W12, continued: the pool manager's `unlock(bytes)` to its callback `CALL`, with its gas

The deployed pool manager from pc `0`, entered with the call data of `unlock(bytes)` (selector
`0x48c89491`) on a `bytes` argument of `0x240` bytes, to the `CALL` back into its caller's
`unlockCallback(bytes)` at pc `0x234b`: 205 own steps, **exactly 1090 gas**; then the `CALL`'s own
step, which opens the child with all but one sixty-fourth of what is left after the account
access, priced at most cold (`2600`).

What the walk assumes of the frame is `Req` (the code, a covered fork, the words the path reads
of the call data, no value, a frame that is not static) and of the world `FlagClear` (the lock
flag's transient word is zero: the read at pc `0x22db`). Nothing here is a premise about outside
code: no step on this path reads return data, an account's balance or code, or storage. The
`CALL`'s target is the frame's caller, whose code the child runs.

The path: the prologue writes the free-memory pointer `0xa0`; the dispatcher's first comparison
(`0x00fdd58e`, with the selector kept under the pointer) and eleven more miss, and the twelfth
hits; `unlock` rejects value, decodes the `bytes` argument, reads the lock flag and finds it
zero, writes `1` into it, and builds the callback's call data at `0xa0`: the selector word of
`unlockCallback(bytes)`, the offset word `0x20`, the length word, the copied bytes and a zero
word after them, 27 words of memory in all. The `CALL`'s input window `0xa0 … 0x324` and its
empty output window extend nothing.

The per-step lines of the thirteen stretches were written from an independent Python trace of
the bytes (pc, opcode, stack and charge at each step); the kernel checks each decode, word and
charge. Every step decodes through the certified trie of the bytes (`codeTrie`).
-/

namespace Blanc.Lift.UniswapV4.PoolManager.GasUnlock

open Jaune Blanc.Lift

/-! ### What the walk reads of the frame and the world -/

/-- The lock flag's transient slot (`Lock.IS_UNLOCKED_SLOT`), the `PUSH32` operand at pc `0x22ba`
(read by the `TLOAD` at `0x22db`) and at pc `0x22e8` (written by the `TSTORE` at `0x2309`). -/
def unlockKey : U256 := 0xc090fc4683624cfc3884e9d8de5eca132f2d0ec062aff75d43c0465d5ceeab23

/-- The lock flag the frame reads: the recipient's transient word at the flag's slot. -/
def lockFlag (W : World) (ctx : CallContext) : U256 :=
  (W.transientStorage.getD ctx.recipient .empty).get unlockKey

/-- **The manager is locked**, as the bytecode tests it at pc `0x22df`: the flag word is zero. -/
def FlagClear (W : World) (ctx : CallContext) : Prop := lockFlag W ctx = 0

/-- The world after the `TSTORE` at pc `0x2309`: `1` written into the lock flag. -/
def unlockedWorld (W : World) (ctx : CallContext) : World :=
  tstoreWorld W ctx.recipient unlockKey 0x1

/-- **What the walk reads of the frame**: the certified code, a covered fork, 644 bytes of call
data whose selector is `unlock(bytes)`' and whose `bytes` argument starts at offset `0x20` and is
`0x240` bytes long; no value sent; and a frame that is not static (the flag is written). -/
structure Req (ctx : CallContext) : Prop where
  code : ctx.code = code
  fork : ctx.block.fork ∈ Blanc.Chain.forks
  size : ctx.calldata.length = 644
  sel : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0) 32 0) >>> (U256.toNat 0xe0) = 0x48c89491
  off : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x4) 32 0) = 0x20
  len : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x24) 32 0) = 0x240
  noValue : ctx.value = 0
  notStatic : ctx.isStatic = false

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

theorem Req.sizeWord (R : Req ctx) : ctx.calldata.length.toU256 = 0x284 := by
  rw [R.size]
  rfl

/-! ### Decoding through the code's trie -/

theorem nextAt_trie {pc : Nat} {n : NextOp}
    (h : nextAtD (getOpT 15 codeTrie.bytes) pc n = true) : nextAt code pc n = true :=
  nextAt_of_agree (getOpT_eq codeTrie) h

theorem jumpAt_trie {pc : Nat} {j : JumpOp}
    (h : jumpAtD (getOpT 15 codeTrie.bytes) pc j = true) : jumpAt code pc j = true :=
  jumpAt_of_agree (getOpT_eq codeTrie) h

theorem jd12 : jumpdestOk code (0x12 : U256).toNat = true := by decide +kernel

theorem jd226a : jumpdestOk code (0x226a : U256).toNat = true := by decide +kernel

theorem jd2f4d : jumpdestOk code (0x2f4d : U256).toNat = true := by decide +kernel

theorem jd22b9 : jumpdestOk code (0x22b9 : U256).toNat = true := by decide +kernel

theorem jd306c : jumpdestOk code (0x306c : U256).toNat = true := by decide +kernel

theorem jd2345 : jumpdestOk code (0x2345 : U256).toNat = true := by decide +kernel

/-! ### The memory the path builds: the `unlockCallback(bytes)` call data at `0xa0` -/

/-- The free-memory pointer's word `0xa0` written into empty memory. -/
abbrev mem0 : Memory := Memory.empty.write (U256.toNat 0x40) (U256.toBytes 0xa0)

/-- The selector word of `unlockCallback(bytes)` (`0x91dd7346`, left-aligned) written at `0xa0`. -/
abbrev mem1 : Memory := mem0.write (U256.toNat 0xa0)
  (U256.toBytes 0x91dd734600000000000000000000000000000000000000000000000000000000)

/-- The offset word `0x20` of the `bytes` argument written at `0xa4`. -/
abbrev mem2 : Memory := mem1.write (U256.toNat 0xa4) (U256.toBytes 0x20)

/-- The length word `0x240` written at `0xc4`. -/
abbrev mem3 : Memory := mem2.write (U256.toNat 0xc4) (U256.toBytes 0x240)

/-- The 576 bytes of the `bytes` argument copied from the call data to `0xe4`. -/
def mem4 (cd : Bytes) : Memory :=
  mem3.write (U256.toNat 0xe4) (cd.sliceD (U256.toNat 0x44) (U256.toNat 0x240) 0)

/-- A zero word written after the copied bytes, at `0x324`: the memory at the `CALL`. -/
def mem5 (cd : Bytes) : Memory := (mem4 cd).write (U256.toNat 0x324) (U256.toBytes 0x0)

theorem mem3_size : mem3.size = 256 := by decide +kernel

/-- Twenty-six words after the copy. -/
theorem mem4_size (cd : Bytes) : (mem4 cd).size = 832 := by
  unfold mem4
  rw [MemoryEffect.write_size (by rw [mem3_size]; decide), sliceD_length, mem3_size]
  decide +kernel

/-- Twenty-seven words at the `CALL`. -/
theorem mem5_size (cd : Bytes) : (mem5 cd).size = 864 := by
  unfold mem5
  rw [MemoryEffect.write_size (by rw [mem4_size]; decide), mem4_size]
  decide +kernel

/-- **The `unlockCallback(bytes)` call data the path builds**: the 644 bytes at `0xa0` of the
memory at the `CALL` are the selector `0x91dd7346`, the offset word `0x20`, the length word
`0x240`, and the 576 bytes of the `bytes` argument, copied from the call data at `0x44`. -/
theorem mem5_callback_calldata (cd : Bytes) :
    Array.sliceD (mem5 cd).data (U256.toNat 0xa0) (U256.toNat 0x284) 0 =
      [0x91, 0xdd, 0x73, 0x46] ++ U256.toBytes 0x20 ++ U256.toBytes 0x240 ++
        cd.sliceD (U256.toNat 0x44) (U256.toNat 0x240) 0 := by
  unfold mem5 mem4
  rw [show U256.toNat 0xe4 = U256.toNat 0xa0 + (4 + 32 + 32) from by decide +kernel,
    show U256.toNat 0x284 =
      4 + 32 + 32 + (cd.sliceD (U256.toNat 0x44) (U256.toNat 0x240) 0).length from by
        rw [sliceD_length]; decide +kernel]
  exact callData_window mem3 _ _ _ _ _ _ _ (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by rw [sliceD_length]; decide +kernel)

/-! ### The thirteen stretches, pc `0` to `0x234b` -/

/-- The prologue (pc `0` to `0x12`, 45 gas): the free-memory pointer `0xa0` is written at `0x40`
(three words of memory), and the call data is found at least four bytes long. -/
theorem prologue {s : Frame.State} {G : Nat} (R : Req ctx)
    (h0 : Sh W s [] Memory.empty G 0)
    (hg : 45 ≤ G)
    (k : ∀ s', Sh W s' [0xa0]
      mem0 G 45 → Reach ⟨0x12, ctx, s'⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  have hc := R.code
  refine h0.push hc (pc := 0) [0xa0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xa0 3 (by decide +kernel) rfl fun s1 h1 => ?_
  refine h1.dup hc 0 (v := 0xa0) rfl (pc := 0x2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 6 rfl fun s2 h2 => ?_
  refine h2.push hc (pc := 0x3) [0x40] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x40 9 (by decide +kernel) rfl fun s3 h3 => ?_
  refine h3.mstore hc (pc := 0x5) (nextAt_trie (by decide +kernel)) (k := 12) (by decide +kernel)
    (by omega) 21 rfl fun s4 h4 => ?_
  refine h4.push hc (pc := 0x6) [0x04] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x4 24 (by decide +kernel) rfl fun s5 h5 => ?_
  refine h5.calldatasize hc (pc := 0x8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 26 rfl fun s6 h6r => ?_
  have h6 := h6r.top_eq R.sizeWord
  refine h6.bin hc (op := .lt) rfl (pc := 0x9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 29 rfl fun s7 h7 => ?_
  refine h7.un hc (op := .iszero) rfl (pc := 0xa) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 32 rfl fun s8 h8 => ?_
  refine h8.push hc (pc := 0xb) [0x00, 0x12] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x12 35 (by decide +kernel) rfl fun s9 h9 => ?_
  refine h9.jumpi_taken hc (pc := 0xe) (jumpAt_trie (by decide +kernel)) (by decide +kernel) jd12
    (by omega) 0x12 45
    (by decide +kernel) rfl fun s10 h10 => ?_
  exact k _ h10

/-- The selector read and the first comparison (pc `0x12` to `0x24`, 39 gas): the selector is
read off the call data's first word, and is not `0x00fdd58e`. -/
theorem selector_read {s : Frame.State} {G : Nat} (R : Req ctx)
    (h10 : Sh W s [0xa0] mem0 G 45)
    (hg : 84 ≤ G)
    (k : ∀ s', Sh W s' [0x48c89491]
      mem0 G 84 → Reach ⟨0x24, ctx, s'⟩ P) :
    Reach ⟨0x12, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h10.jumpdest hc (pc := 0x12) (jumpAt_trie (by decide +kernel)) (by omega) 46 rfl fun s11
    h11 => ?_
  refine h11.push0 hc (pc := 0x13) (by decide) (nextAt_trie (by decide +kernel)) hop.1 (by omega)
    (of_decide_eq_true rfl) 48 rfl fun s12 h12 => ?_
  refine h12.calldataload hc (pc := 0x14) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 51 rfl fun s13 h13 => ?_
  refine h13.push hc (pc := 0x15) [0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xe0 54 (by decide +kernel) rfl fun s14 h14 => ?_
  refine h14.shr hc (pc := 0x17) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl) 57 rfl fun s15 h15r => ?_
  have h15 := h15r.top_eq R.sel
  refine h15.swap hc 0 (S' := [0xa0, 0x48c89491]) rfl (pc := 0x18) (nextAt_trie (by decide +kernel))
    (by omega) 60 rfl fun s16 h16 => ?_
  refine h16.dup hc 1 (v := 0x48c89491) rfl (pc := 0x19) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 63 rfl fun s17 h17 => ?_
  refine h17.push hc (pc := 0x1a) [0xfd, 0xd5, 0x8e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xfdd58e 66 (by decide +kernel) rfl fun s18 h18 => ?_
  refine h18.bin hc (op := .eq) rfl (pc := 0x1e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 69 rfl fun s19 h19 => ?_
  refine h19.push hc (pc := 0x1f) [0x2c, 0xd5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2cd5 72 (by decide +kernel) rfl fun s20 h20 => ?_
  refine h20.jumpi_fall hc (pc := 0x22) (jumpAt_trie (by decide +kernel)) (by omega) 82 rfl fun s21
    h21 => ?_
  refine h21.pop hc (pc := 0x23) (nextAt_trie (by decide +kernel)) (by omega) 84 rfl fun s22 h22 =>
    ?_
  exact k _ h22

/-- Five comparisons of the dispatcher that miss (pc `0x24` to `0x5b`, 110 gas, 22 each). -/
theorem dispatch_a {s : Frame.State} {G : Nat} (R : Req ctx)
    (h22 : Sh W s [0x48c89491] mem0 G 84)
    (hg : 194 ≤ G)
    (k : ∀ s', Sh W s' [0x48c89491]
      mem0 G 194 → Reach ⟨0x5b, ctx, s'⟩ P) :
    Reach ⟨0x24, ctx, s⟩ P := by
  have hc := R.code
  refine h22.dup hc 0 (v := 0x48c89491) rfl (pc := 0x24) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 87 rfl fun s23 h23 => ?_
  refine h23.push hc (pc := 0x25) [0x01, 0xff, 0xc9, 0xa7] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x1ffc9a7 90 (by decide +kernel) rfl fun s24 h24 => ?_
  refine h24.bin hc (op := .eq) rfl (pc := 0x2a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 93 rfl fun s25 h25 => ?_
  refine h25.push hc (pc := 0x2b) [0x2c, 0x16] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2c16 96 (by decide +kernel) rfl fun s26 h26 => ?_
  refine h26.jumpi_fall hc (pc := 0x2e) (jumpAt_trie (by decide +kernel)) (by omega) 106 rfl fun
    s27 h27 => ?_
  refine h27.dup hc 0 (v := 0x48c89491) rfl (pc := 0x2f) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 109 rfl fun s28 h28 => ?_
  refine h28.push hc (pc := 0x30) [0x09, 0x5b, 0xcd, 0xb6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x95bcdb6 112 (by decide +kernel) rfl fun s29 h29 => ?_
  refine h29.bin hc (op := .eq) rfl (pc := 0x35) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 115 rfl fun s30 h30 => ?_
  refine h30.push hc (pc := 0x36) [0x2b, 0x6c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b6c 118 (by decide +kernel) rfl fun s31 h31 => ?_
  refine h31.jumpi_fall hc (pc := 0x39) (jumpAt_trie (by decide +kernel)) (by omega) 128 rfl fun
    s32 h32 => ?_
  refine h32.dup hc 0 (v := 0x48c89491) rfl (pc := 0x3a) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 131 rfl fun s33 h33 => ?_
  refine h33.push hc (pc := 0x3b) [0x0b, 0x0d, 0x9c, 0x09] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xb0d9c09 134 (by decide +kernel) rfl fun s34 h34 => ?_
  refine h34.bin hc (op := .eq) rfl (pc := 0x40) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 137 rfl fun s35 h35 => ?_
  refine h35.push hc (pc := 0x41) [0x2a, 0xe0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2ae0 140 (by decide +kernel) rfl fun s36 h36 => ?_
  refine h36.jumpi_fall hc (pc := 0x44) (jumpAt_trie (by decide +kernel)) (by omega) 150 rfl fun
    s37 h37 => ?_
  refine h37.dup hc 0 (v := 0x48c89491) rfl (pc := 0x45) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 153 rfl fun s38 h38 => ?_
  refine h38.push hc (pc := 0x46) [0x11, 0xda, 0x60, 0xb4] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x11da60b4 156 (by decide +kernel) rfl fun s39 h39 => ?_
  refine h39.bin hc (op := .eq) rfl (pc := 0x4b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 159 rfl fun s40 h40 => ?_
  refine h40.push hc (pc := 0x4c) [0x2a, 0x85] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a85 162 (by decide +kernel) rfl fun s41 h41 => ?_
  refine h41.jumpi_fall hc (pc := 0x4f) (jumpAt_trie (by decide +kernel)) (by omega) 172 rfl fun
    s42 h42 => ?_
  refine h42.dup hc 0 (v := 0x48c89491) rfl (pc := 0x50) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 175 rfl fun s43 h43 => ?_
  refine h43.push hc (pc := 0x51) [0x15, 0x6e, 0x29, 0xf6] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x156e29f6 178 (by decide +kernel) rfl fun s44 h44 => ?_
  refine h44.bin hc (op := .eq) rfl (pc := 0x56) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 181 rfl fun s45 h45 => ?_
  refine h45.push hc (pc := 0x57) [0x29, 0xd5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x29d5 184 (by decide +kernel) rfl fun s46 h46 => ?_
  refine h46.jumpi_fall hc (pc := 0x5a) (jumpAt_trie (by decide +kernel)) (by omega) 194 rfl fun
    s47 h47 => ?_
  exact k _ h47

/-- Five more comparisons that miss (pc `0x5b` to `0x92`, 110 gas). -/
theorem dispatch_b {s : Frame.State} {G : Nat} (R : Req ctx)
    (h47 : Sh W s [0x48c89491] mem0 G 194)
    (hg : 304 ≤ G)
    (k : ∀ s', Sh W s' [0x48c89491]
      mem0 G 304 → Reach ⟨0x92, ctx, s'⟩ P) :
    Reach ⟨0x5b, ctx, s⟩ P := by
  have hc := R.code
  refine h47.dup hc 0 (v := 0x48c89491) rfl (pc := 0x5b) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 197 rfl fun s48 h48 => ?_
  refine h48.push hc (pc := 0x5c) [0x1e, 0x2e, 0xae, 0xaf] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x1e2eaeaf 200 (by decide +kernel) rfl fun s49 h49 => ?_
  refine h49.bin hc (op := .eq) rfl (pc := 0x61) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 203 rfl fun s50 h50 => ?_
  refine h50.push hc (pc := 0x62) [0x29, 0x9b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x299b 206 (by decide +kernel) rfl fun s51 h51 => ?_
  refine h51.jumpi_fall hc (pc := 0x65) (jumpAt_trie (by decide +kernel)) (by omega) 216 rfl fun
    s52 h52 => ?_
  refine h52.dup hc 0 (v := 0x48c89491) rfl (pc := 0x66) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 219 rfl fun s53 h53 => ?_
  refine h53.push hc (pc := 0x67) [0x23, 0x42, 0x66, 0xd7] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x234266d7 222 (by decide +kernel) rfl fun s54 h54 => ?_
  refine h54.bin hc (op := .eq) rfl (pc := 0x6c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 225 rfl fun s55 h55 => ?_
  refine h55.push hc (pc := 0x6d) [0x26, 0xfc] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x26fc 228 (by decide +kernel) rfl fun s56 h56 => ?_
  refine h56.jumpi_fall hc (pc := 0x70) (jumpAt_trie (by decide +kernel)) (by omega) 238 rfl fun
    s57 h57 => ?_
  refine h57.dup hc 0 (v := 0x48c89491) rfl (pc := 0x71) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 241 rfl fun s58 h58 => ?_
  refine h58.push hc (pc := 0x72) [0x2d, 0x77, 0x13, 0x89] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x2d771389 244 (by decide +kernel) rfl fun s59 h59 => ?_
  refine h59.bin hc (op := .eq) rfl (pc := 0x77) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 247 rfl fun s60 h60 => ?_
  refine h60.push hc (pc := 0x78) [0x26, 0x51] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2651 250 (by decide +kernel) rfl fun s61 h61 => ?_
  refine h61.jumpi_fall hc (pc := 0x7b) (jumpAt_trie (by decide +kernel)) (by omega) 260 rfl fun
    s62 h62 => ?_
  refine h62.dup hc 0 (v := 0x48c89491) rfl (pc := 0x7c) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 263 rfl fun s63 h63 => ?_
  refine h63.push hc (pc := 0x7d) [0x35, 0xfd, 0x63, 0x1a] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x35fd631a 266 (by decide +kernel) rfl fun s64 h64 => ?_
  refine h64.bin hc (op := .eq) rfl (pc := 0x82) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 269 rfl fun s65 h65 => ?_
  refine h65.push hc (pc := 0x83) [0x25, 0xdd] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x25dd 272 (by decide +kernel) rfl fun s66 h66 => ?_
  refine h66.jumpi_fall hc (pc := 0x86) (jumpAt_trie (by decide +kernel)) (by omega) 282 rfl fun
    s67 h67 => ?_
  refine h67.dup hc 0 (v := 0x48c89491) rfl (pc := 0x87) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 285 rfl fun s68 h68 => ?_
  refine h68.push hc (pc := 0x88) [0x3d, 0xd4, 0x5a, 0xdb] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x3dd45adb 288 (by decide +kernel) rfl fun s69 h69 => ?_
  refine h69.bin hc (op := .eq) rfl (pc := 0x8d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 291 rfl fun s70 h70 => ?_
  refine h70.push hc (pc := 0x8e) [0x25, 0x79] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2579 294 (by decide +kernel) rfl fun s71 h71 => ?_
  refine h71.jumpi_fall hc (pc := 0x91) (jumpAt_trie (by decide +kernel)) (by omega) 304 rfl fun
    s72 h72 => ?_
  exact k _ h72

/-- One more comparison that misses and the one that hits, `unlock(bytes)`'s (pc `0x92` to
`0x226a`, 44 gas). -/
theorem dispatch_c {s : Frame.State} {G : Nat} (R : Req ctx)
    (h72 : Sh W s [0x48c89491] mem0 G 304)
    (hg : 348 ≤ G)
    (k : ∀ s', Sh W s' [0x48c89491]
      mem0 G 348 → Reach ⟨0x226a, ctx, s'⟩ P) :
    Reach ⟨0x92, ctx, s⟩ P := by
  have hc := R.code
  refine h72.dup hc 0 (v := 0x48c89491) rfl (pc := 0x92) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 307 rfl fun s73 h73 => ?_
  refine h73.push hc (pc := 0x93) [0x42, 0x6a, 0x84, 0x93] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x426a8493 310 (by decide +kernel) rfl fun s74 h74 => ?_
  refine h74.bin hc (op := .eq) rfl (pc := 0x98) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 313 rfl fun s75 h75 => ?_
  refine h75.push hc (pc := 0x99) [0x24, 0xf5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x24f5 316 (by decide +kernel) rfl fun s76 h76 => ?_
  refine h76.jumpi_fall hc (pc := 0x9c) (jumpAt_trie (by decide +kernel)) (by omega) 326 rfl fun
    s77 h77 => ?_
  refine h77.dup hc 0 (v := 0x48c89491) rfl (pc := 0x9d) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 329 rfl fun s78 h78 => ?_
  refine h78.push hc (pc := 0x9e) [0x48, 0xc8, 0x94, 0x91] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0x48c89491 332 (by decide +kernel) rfl fun s79 h79 => ?_
  refine h79.bin hc (op := .eq) rfl (pc := 0xa3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 335 rfl fun s80 h80 => ?_
  refine h80.push hc (pc := 0xa4) [0x22, 0x6a] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x226a 338 (by decide +kernel) rfl fun s81 h81 => ?_
  refine h81.jumpi_taken hc (pc := 0xa7) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    jd226a (by omega) 0x226a 348
    (by decide +kernel) rfl fun s82 h82 => ?_
  exact k _ h82

/-- The head of `unlock` (pc `0x226a` to `0x2f4d`, 99 gas): no value was sent, the call data is
long enough for one argument, the `bytes` offset is in range, and the decoder of the `bytes`
argument is entered. -/
theorem unlock_head {s : Frame.State} {G : Nat} (R : Req ctx)
    (h82 : Sh W s [0x48c89491] mem0 G 348)
    (hg : 447 ≤ G)
    (k : ∀ s', Sh W s' [0x24, 0x284, 0x22b9, 0x48c89491]
      mem0 G 447 → Reach ⟨0x2f4d, ctx, s'⟩ P) :
    Reach ⟨0x226a, ctx, s⟩ P := by
  have hc := R.code
  refine h82.jumpdest hc (pc := 0x226a) (jumpAt_trie (by decide +kernel)) (by omega) 349 rfl fun
    s83 h83 => ?_
  refine h83.callvalue hc (pc := 0x226b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 351 rfl fun s84 h84r => ?_
  have h84 := h84r.top_eq R.noValue
  refine h84.push hc (pc := 0x226c) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 354 (by decide +kernel) rfl fun s85 h85 => ?_
  refine h85.jumpi_fall hc (pc := 0x226f) (jumpAt_trie (by decide +kernel)) (by omega) 364 rfl fun
    s86 h86 => ?_
  refine h86.push hc (pc := 0x2270) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 367 (by decide +kernel) rfl fun s87 h87 => ?_
  refine h87.push hc (pc := 0x2272) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xfc] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc 370 (by decide +kernel) rfl
    fun s88 h88 => ?_
  refine h88.calldatasize hc (pc := 0x2293) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 372 rfl fun s89 h89r => ?_
  have h89 := h89r.top_eq R.sizeWord
  refine h89.bin hc (op := .add) rfl (pc := 0x2294) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x280 (by decide +kernel) 375 rfl fun s90 h90 => ?_
  refine h90.bin hc (op := .slt) rfl (pc := 0x2295) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 378 rfl fun s91 h91 => ?_
  refine h91.push hc (pc := 0x2296) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 381 (by decide +kernel) rfl fun s92 h92 => ?_
  refine h92.jumpi_fall hc (pc := 0x2299) (jumpAt_trie (by decide +kernel)) (by omega) 391 rfl fun
    s93 h93 => ?_
  refine h93.push hc (pc := 0x229a) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 394 (by decide +kernel) rfl fun s94 h94 => ?_
  refine h94.calldataload hc (pc := 0x229c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 397 rfl fun s95 h95r => ?_
  have h95 := h95r.top_eq R.off
  refine h95.push hc (pc := 0x229d) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 400 (by decide +kernel) rfl fun s96 h96 => ?_
  refine h96.dup hc 1 (v := 0x20) rfl (pc := 0x22a6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 403 rfl fun s97 h97 => ?_
  refine h97.bin hc (op := .gt) rfl (pc := 0x22a7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 406 rfl fun s98 h98 => ?_
  refine h98.push hc (pc := 0x22a8) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 409 (by decide +kernel) rfl fun s99 h99 => ?_
  refine h99.jumpi_fall hc (pc := 0x22ab) (jumpAt_trie (by decide +kernel)) (by omega) 419 rfl fun
    s100 h100 => ?_
  refine h100.push hc (pc := 0x22ac) [0x22, 0xb9] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x22b9 422 (by decide +kernel) rfl fun s101 h101 => ?_
  refine h101.swap hc 0 (S' := [0x20, 0x22b9, 0x48c89491]) rfl (pc := 0x22af)
    (nextAt_trie (by decide +kernel))
    (by omega) 425 rfl fun s102 h102 => ?_
  refine h102.calldatasize hc (pc := 0x22b0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 427 rfl fun s103 h103r => ?_
  have h103 := h103r.top_eq R.sizeWord
  refine h103.swap hc 0 (S' := [0x20, 0x284, 0x22b9, 0x48c89491]) rfl (pc := 0x22b1)
    (nextAt_trie (by decide +kernel))
    (by omega) 430 rfl fun s104 h104 => ?_
  refine h104.push hc (pc := 0x22b2) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 433 (by decide +kernel) rfl fun s105 h105 => ?_
  refine h105.bin hc (op := .add) rfl (pc := 0x22b4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x24 (by decide +kernel) 436 rfl fun s106 h106 => ?_
  refine h106.push hc (pc := 0x22b5) [0x2f, 0x4d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2f4d 439 (by decide +kernel) rfl fun s107 h107 => ?_
  refine h107.jump hc (pc := 0x22b8) (jumpAt_trie (by decide +kernel)) jd2f4d (by omega) 0x2f4d 447
    (by decide +kernel) rfl fun s108 h108 => ?_
  exact k _ h108

/-- The `bytes` decoder, first half (pc `0x2f4d` to `0x2f6c`, 66 gas): the offset leaves room for
the length word, and the length read is in range. -/
theorem decode_bytes_a {s : Frame.State} {G : Nat} (R : Req ctx)
    (h108 : Sh W s [0x24, 0x284, 0x22b9, 0x48c89491] mem0 G 447)
    (hg : 513 ≤ G)
    (k : ∀ s', Sh W s' [0x284, 0x22b9, 0x240, 0x24, 0x48c89491]
      mem0 G 513 → Reach ⟨0x2f6c, ctx, s'⟩ P) :
    Reach ⟨0x2f4d, ctx, s⟩ P := by
  have hc := R.code
  refine h108.jumpdest hc (pc := 0x2f4d) (jumpAt_trie (by decide +kernel)) (by omega) 448 rfl fun
    s109 h109 => ?_
  refine h109.swap hc 1 (S' := [0x22b9, 0x284, 0x24, 0x48c89491]) rfl (pc := 0x2f4e)
    (nextAt_trie (by decide +kernel))
    (by omega) 451 rfl fun s110 h110 => ?_
  refine h110.dup hc 1 (v := 0x284) rfl (pc := 0x2f4f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 454 rfl fun s111 h111 => ?_
  refine h111.push hc (pc := 0x2f50) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 457 (by decide +kernel) rfl fun s112 h112 => ?_
  refine h112.dup hc 4 (v := 0x24) rfl (pc := 0x2f52) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 460 rfl fun s113 h113 => ?_
  refine h113.bin hc (op := .add) rfl (pc := 0x2f53) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x43 (by decide +kernel) 463 rfl fun s114 h114 => ?_
  refine h114.bin hc (op := .slt) rfl (pc := 0x2f54) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 466 rfl fun s115 h115 => ?_
  refine h115.un hc (op := .iszero) rfl (pc := 0x2f55) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 469 rfl fun s116 h116 => ?_
  refine h116.push hc (pc := 0x2f56) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 472 (by decide +kernel) rfl fun s117 h117 => ?_
  refine h117.jumpi_fall hc (pc := 0x2f59) (jumpAt_trie (by decide +kernel)) (by omega) 482 rfl fun
    s118 h118 => ?_
  refine h118.dup hc 2 (v := 0x24) rfl (pc := 0x2f5a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 485 rfl fun s119 h119 => ?_
  refine h119.calldataload hc (pc := 0x2f5b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 488 rfl fun s120 h120r => ?_
  have h120 := h120r.top_eq R.len
  refine h120.swap hc 1 (S' := [0x284, 0x22b9, 0x240, 0x24, 0x48c89491]) rfl (pc := 0x2f5c)
    (nextAt_trie (by decide +kernel))
    (by omega) 491 rfl fun s121 h121 => ?_
  refine h121.push hc (pc := 0x2f5d) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 494 (by decide +kernel) rfl fun s122 h122 => ?_
  refine h122.dup hc 3 (v := 0x240) rfl (pc := 0x2f66) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 497 rfl fun s123 h123 => ?_
  refine h123.bin hc (op := .gt) rfl (pc := 0x2f67) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 500 rfl fun s124 h124 => ?_
  refine h124.push hc (pc := 0x2f68) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 503 (by decide +kernel) rfl fun s125 h125 => ?_
  refine h125.jumpi_fall hc (pc := 0x2f6b) (jumpAt_trie (by decide +kernel)) (by omega) 513 rfl fun
    s126 h126 => ?_
  exact k _ h126

/-- The `bytes` decoder, second half (pc `0x2f6c` to `0x22b9`, 48 gas): the data ends inside the
call data; back in the body with the data's offset `0x44` and length `0x240`. -/
theorem decode_bytes_b {s : Frame.State} {G : Nat} (R : Req ctx)
    (h126 : Sh W s [0x284, 0x22b9, 0x240, 0x24, 0x48c89491] mem0 G 513)
    (hg : 561 ≤ G)
    (k : ∀ s', Sh W s' [0x240, 0x44, 0x48c89491]
      mem0 G 561 → Reach ⟨0x22b9, ctx, s'⟩ P) :
    Reach ⟨0x2f6c, ctx, s⟩ P := by
  have hc := R.code
  refine h126.push hc (pc := 0x2f6c) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 516 (by decide +kernel) rfl fun s127 h127 => ?_
  refine h127.dup hc 3 (v := 0x240) rfl (pc := 0x2f6e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 519 rfl fun s128 h128 => ?_
  refine h128.dup hc 1 (v := 0x20) rfl (pc := 0x2f6f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 522 rfl fun s129 h129 => ?_
  refine h129.dup hc 6 (v := 0x24) rfl (pc := 0x2f70) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 525 rfl fun s130 h130 => ?_
  refine h130.bin hc (op := .add) rfl (pc := 0x2f71) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x44 (by decide +kernel) 528 rfl fun s131 h131 => ?_
  refine h131.swap hc 5 (S' := [0x24, 0x240, 0x20, 0x284, 0x22b9, 0x240, 0x44, 0x48c89491]) rfl (pc
    := 0x2f72) (nextAt_trie (by decide +kernel))
    (by omega) 531 rfl fun s132 h132 => ?_
  refine h132.bin hc (op := .add) rfl (pc := 0x2f73) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x264 (by decide +kernel) 534 rfl fun s133 h133 => ?_
  refine h133.bin hc (op := .add) rfl (pc := 0x2f74) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x284 (by decide +kernel) 537 rfl fun s134 h134 => ?_
  refine h134.bin hc (op := .gt) rfl (pc := 0x2f75) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 540 rfl fun s135 h135 => ?_
  refine h135.push hc (pc := 0x2f76) [0x03, 0x30] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x330 543 (by decide +kernel) rfl fun s136 h136 => ?_
  refine h136.jumpi_fall hc (pc := 0x2f79) (jumpAt_trie (by decide +kernel)) (by omega) 553 rfl fun
    s137 h137 => ?_
  refine h137.jump hc (pc := 0x2f7a) (jumpAt_trie (by decide +kernel)) jd22b9 (by omega) 0x22b9 561
    (by decide +kernel) rfl fun s138 h138 => ?_
  exact k _ h138

/-- The lock (pc `0x22b9` to `0x230a`, 234 gas): the lock flag's transient word is read and found
zero (`FlagClear`), and `1` is written into it (`unlockedWorld`). -/
theorem lock_test_and_set {s : Frame.State} {G : Nat} (R : Req ctx) (hlock : FlagClear W ctx)
    (h138 : Sh W s [0x240, 0x44, 0x48c89491] mem0 G 561)
    (hg : 795 ≤ G)
    (k : ∀ s', Sh (unlockedWorld W ctx) s' [0x240, 0x44, 0x0, 0x2345, 0x48c89491]
      mem0 G 795 → Reach ⟨0x230a, ctx, s'⟩ P) :
    Reach ⟨0x22b9, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  have hacc := forks_access _ R.fork
  refine h138.jumpdest hc (pc := 0x22b9) (jumpAt_trie (by decide +kernel)) (by omega) 562 rfl fun
    s139 h139 => ?_
  refine h139.push hc (pc := 0x22ba) [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84,
    0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0,
    0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    unlockKey 565 (by decide +kernel) rfl fun s140 h140 => ?_
  refine h140.tload hc (pc := 0x22db) (nextAt_trie (by decide +kernel)) hacc.1 (by omega)
    (of_decide_eq_true rfl) 665 rfl fun s141 h141r => ?_
  have h141 := h141r.top_eq hlock
  refine h141.push hc (pc := 0x22dc) [0x24, 0xcd] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x24cd 668 (by decide +kernel) rfl fun s142 h142 => ?_
  refine h142.jumpi_fall hc (pc := 0x22df) (jumpAt_trie (by decide +kernel)) (by omega) 678 rfl fun
    s143 h143 => ?_
  refine h143.push hc (pc := 0x22e0) [0x23, 0x45] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2345 681 (by decide +kernel) rfl fun s144 h144 => ?_
  refine h144.swap hc 1 (S' := [0x44, 0x240, 0x2345, 0x48c89491]) rfl (pc := 0x22e3)
    (nextAt_trie (by decide +kernel))
    (by omega) 684 rfl fun s145 h145 => ?_
  refine h145.push0 hc (pc := 0x22e4) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 686 rfl fun s146 h146 => ?_
  refine h146.swap hc 1 (S' := [0x240, 0x44, 0x0, 0x2345, 0x48c89491]) rfl (pc := 0x22e5)
    (nextAt_trie (by decide +kernel))
    (by omega) 689 rfl fun s147 h147 => ?_
  refine h147.push hc (pc := 0x22e6) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 692 (by decide +kernel) rfl fun s148 h148 => ?_
  refine h148.push hc (pc := 0x22e8) [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84,
    0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13, 0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0,
    0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    unlockKey 695 (by decide +kernel) rfl fun s149 h149 => ?_
  refine h149.tstore hc (pc := 0x2309) (nextAt_trie (by decide +kernel)) hacc.1 R.notStatic
    (by omega) 795 rfl fun s150 h150 => ?_
  exact k _ h150

/-- The head of the callback's call data (pc `0x230a` to `0x306c`, 80 gas): the free-memory
pointer `0xa0` is read, the selector word of `unlockCallback(bytes)` and the offset word `0x20`
are written, and the `bytes` encoder is entered. -/
theorem callback_head {s : Frame.State} {G : Nat} (R : Req ctx)
    (h150 : Sh (unlockedWorld W ctx) s [0x240, 0x44, 0x0, 0x2345, 0x48c89491] mem0 G 795)
    (hg : 875 ≤ G)
    (k : ∀ s', Sh (unlockedWorld W ctx) s' [0x44, 0x240, 0xc4, 0x2345, 0xa0, 0xa0, 0x0, 0xa0,
    0x48c89491]
      mem2 G 875 → Reach ⟨0x306c, ctx, s'⟩ P) :
    Reach ⟨0x230a, ctx, s⟩ P := by
  have hc := R.code
  refine h150.push hc (pc := 0x230a) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 798 (by decide +kernel) rfl fun s151 h151 => ?_
  refine h151.mload hc (pc := 0x230c) (nextAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) (of_decide_eq_true rfl)
    0xa0 (by decide +kernel) 801 rfl fun s152 h152 => ?_
  refine h152.swap hc 3 (S' := [0x2345, 0x240, 0x44, 0x0, 0xa0, 0x48c89491]) rfl (pc := 0x230d)
    (nextAt_trie (by decide +kernel))
    (by omega) 804 rfl fun s153 h153 => ?_
  refine h153.dup hc 4 (v := 0xa0) rfl (pc := 0x230e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 807 rfl fun s154 h154 => ?_
  refine h154.swap hc 2 (S' := [0x44, 0x2345, 0x240, 0xa0, 0x0, 0xa0, 0x48c89491]) rfl (pc :=
    0x230f) (nextAt_trie (by decide +kernel))
    (by omega) 810 rfl fun s155 h155 => ?_
  refine h155.dup hc 3 (v := 0xa0) rfl (pc := 0x2310) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 813 rfl fun s156 h156 => ?_
  refine h156.swap hc 2 (S' := [0x240, 0x44, 0x2345, 0xa0, 0xa0, 0x0, 0xa0, 0x48c89491]) rfl (pc :=
    0x2311) (nextAt_trie (by decide +kernel))
    (by omega) 816 rfl fun s157 h157 => ?_
  refine h157.push hc (pc := 0x2312) [0x91, 0xdd, 0x73, 0x46, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x91dd734600000000000000000000000000000000000000000000000000000000 819 (by decide +kernel) rfl
    fun s158 h158 => ?_
  refine h158.dup hc 4 (v := 0xa0) rfl (pc := 0x2333) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 822 rfl fun s159 h159 => ?_
  refine h159.mstore hc (pc := 0x2334) (nextAt_trie (by decide +kernel)) (k := 12)
    (by decide +kernel) (by omega) 834 rfl fun s160 h160 => ?_
  refine h160.push hc (pc := 0x2335) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 837 (by decide +kernel) rfl fun s161 h161 => ?_
  refine h161.push hc (pc := 0x2337) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 840 (by decide +kernel) rfl fun s162 h162 => ?_
  refine h162.dup hc 5 (v := 0xa0) rfl (pc := 0x2339) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 843 rfl fun s163 h163 => ?_
  refine h163.bin hc (op := .add) rfl (pc := 0x233a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa4 (by decide +kernel) 846 rfl fun s164 h164 => ?_
  refine h164.mstore hc (pc := 0x233b) (nextAt_trie (by decide +kernel)) (k := 6)
    (by decide +kernel) (by omega) 852 rfl fun s165 h165 => ?_
  refine h165.push hc (pc := 0x233c) [0x24] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x24 855 (by decide +kernel) rfl fun s166 h166 => ?_
  refine h166.dup hc 4 (v := 0xa0) rfl (pc := 0x233e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 858 rfl fun s167 h167 => ?_
  refine h167.bin hc (op := .add) rfl (pc := 0x233f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc4 (by decide +kernel) 861 rfl fun s168 h168 => ?_
  refine h168.swap hc 1 (S' := [0x44, 0x240, 0xc4, 0x2345, 0xa0, 0xa0, 0x0, 0xa0, 0x48c89491]) rfl
    (pc := 0x2340) (nextAt_trie (by decide +kernel))
    (by omega) 864 rfl fun s169 h169 => ?_
  refine h169.push hc (pc := 0x2341) [0x30, 0x6c] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x306c 867 (by decide +kernel) rfl fun s170 h170 => ?_
  refine h170.jump hc (pc := 0x2344) (jumpAt_trie (by decide +kernel)) jd306c (by omega) 0x306c 875
    (by decide +kernel) rfl fun s171 h171 => ?_
  exact k _ h171

/-- The `bytes` encoder, first half (pc `0x306c` to `0x309d`, 155 gas): the length word is written
and the 576 bytes are copied from the call data (112 gas: 3, 54 for 18 words, 55 for the
extension from 8 words to 26). -/
theorem encode_bytes_a {s : Frame.State} {G : Nat} (R : Req ctx)
    (h171 : Sh (unlockedWorld W ctx) s [0x44, 0x240, 0xc4, 0x2345, 0xa0, 0xa0, 0x0, 0xa0,
    0x48c89491] mem2 G 875)
    (hg : 1030 ≤ G)
    (k : ∀ s', Sh (unlockedWorld W ctx) s' [0x240, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0xc4, 0x20, 0x2345, 0xa0,
    0xa0, 0x0, 0xa0, 0x48c89491]
      (mem4 ctx.calldata) G 1030 → Reach ⟨0x309d, ctx, s'⟩ P) :
    Reach ⟨0x306c, ctx, s⟩ P := by
  have hc := R.code
  refine h171.jumpdest hc (pc := 0x306c) (jumpAt_trie (by decide +kernel)) (by omega) 876 rfl fun
    s172 h172 => ?_
  refine h172.push hc (pc := 0x306d) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 879 (by decide +kernel) rfl fun s173 h173 => ?_
  refine h173.dup hc 2 (v := 0x240) rfl (pc := 0x306f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 882 rfl fun s174 h174 => ?_
  refine h174.push hc (pc := 0x3070) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 885 (by decide +kernel) rfl fun s175 h175 => ?_
  refine h175.swap hc 4 (S' := [0xc4, 0x240, 0x1f, 0x44, 0x240, 0x20, 0x2345, 0xa0, 0xa0, 0x0,
    0xa0, 0x48c89491]) rfl (pc := 0x3072) (nextAt_trie (by decide +kernel))
    (by omega) 888 rfl fun s176 h176 => ?_
  refine h176.swap hc 3 (S' := [0x240, 0x240, 0x1f, 0x44, 0xc4, 0x20, 0x2345, 0xa0, 0xa0, 0x0,
    0xa0, 0x48c89491]) rfl (pc := 0x3073) (nextAt_trie (by decide +kernel))
    (by omega) 891 rfl fun s177 h177 => ?_
  refine h177.push hc (pc := 0x3074) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 894 (by decide +kernel) rfl
    fun s178 h178 => ?_
  refine h178.swap hc 3 (S' := [0x44, 0x240, 0x240, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0xc4, 0x20, 0x2345, 0xa0,
    0xa0, 0x0, 0xa0, 0x48c89491]) rfl (pc := 0x3095) (nextAt_trie (by decide +kernel))
    (by omega) 897 rfl fun s179 h179 => ?_
  refine h179.dup hc 1 (v := 0x240) rfl (pc := 0x3096) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 900 rfl fun s180 h180 => ?_
  refine h180.dup hc 6 (v := 0xc4) rfl (pc := 0x3097) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 903 rfl fun s181 h181 => ?_
  refine h181.mstore hc (pc := 0x3098) (nextAt_trie (by decide +kernel)) (k := 6)
    (by decide +kernel) (by omega) 909 rfl fun s182 h182 => ?_
  refine h182.dup hc 6 (v := 0x20) rfl (pc := 0x3099) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 912 rfl fun s183 h183 => ?_
  refine h183.dup hc 6 (v := 0xc4) rfl (pc := 0x309a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 915 rfl fun s184 h184 => ?_
  refine h184.bin hc (op := .add) rfl (pc := 0x309b) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xe4 (by decide +kernel) 918 rfl fun s185 h185 => ?_
  refine h185.calldatacopy hc (pc := 0x309c) (nextAt_trie (by decide +kernel)) (k := 112)
    (by decide +kernel) (by omega) 1030 rfl fun s186 h186 => ?_
  exact k _ h186

/-- The `bytes` encoder, second half (pc `0x309d` to `0x2345`, 46 gas): a zero word is written
after the data (the 27th word of memory), and the padded end `0x324` is returned. -/
theorem encode_bytes_b {s : Frame.State} {G : Nat} (R : Req ctx)
    (h186 : Sh (unlockedWorld W ctx) s [0x240, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0xc4, 0x20, 0x2345, 0xa0,
    0xa0, 0x0, 0xa0, 0x48c89491] (mem4 ctx.calldata) G 1030)
    (hg : 1076 ≤ G)
    (k : ∀ s', Sh (unlockedWorld W ctx) s' [0x324, 0xa0, 0xa0, 0x0, 0xa0, 0x48c89491]
      (mem5 ctx.calldata) G 1076 → Reach ⟨0x2345, ctx, s'⟩ P) :
    Reach ⟨0x309d, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h186.push0 hc (pc := 0x309d) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1032 rfl fun s187 h187 => ?_
  refine h187.dup hc 5 (v := 0x20) rfl (pc := 0x309e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1035 rfl fun s188 h188 => ?_
  refine h188.dup hc 2 (v := 0x240) rfl (pc := 0x309f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1038 rfl fun s189 h189 => ?_
  refine h189.dup hc 6 (v := 0xc4) rfl (pc := 0x30a0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1041 rfl fun s190 h190 => ?_
  refine h190.bin hc (op := .add) rfl (pc := 0x30a1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x304 (by decide +kernel) 1044 rfl fun s191 h191 => ?_
  refine h191.bin hc (op := .add) rfl (pc := 0x30a2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x324 (by decide +kernel) 1047 rfl fun s192 h192 => ?_
  refine h192.mstore hc (pc := 0x30a3) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [mem4_size]; decide +kernel) (by omega) 1053 rfl fun s193 h193 => ?_
  refine h193.bin hc (op := .add) rfl (pc := 0x30a4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x25f (by decide +kernel) 1056 rfl fun s194 h194 => ?_
  refine h194.bin hc (op := .and) rfl (pc := 0x30a5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x240 (by decide +kernel) 1059 rfl fun s195 h195 => ?_
  refine h195.bin hc (op := .add) rfl (pc := 0x30a6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x304 (by decide +kernel) 1062 rfl fun s196 h196 => ?_
  refine h196.bin hc (op := .add) rfl (pc := 0x30a7) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x324 (by decide +kernel) 1065 rfl fun s197 h197 => ?_
  refine h197.swap hc 0 (S' := [0x2345, 0x324, 0xa0, 0xa0, 0x0, 0xa0, 0x48c89491]) rfl (pc :=
    0x30a8) (nextAt_trie (by decide +kernel))
    (by omega) 1068 rfl fun s198 h198 => ?_
  refine h198.jump hc (pc := 0x30a9) (jumpAt_trie (by decide +kernel)) jd2345 (by omega) 0x2345
    1076 (by decide +kernel) rfl fun s199 h199 => ?_
  exact k _ h199

/-- The operands of the `CALL` (pc `0x2345` to `0x234b`, 14 gas): input window `0xa0`, `0x284`;
output window `0xa0`, `0`; no value; the caller's address; and `GAS`, which pushes exactly
`G − 1090`. -/
theorem call_operands {s : Frame.State} {G : Nat} (R : Req ctx)
    (h199 : Sh (unlockedWorld W ctx) s [0x324, 0xa0, 0xa0, 0x0, 0xa0, 0x48c89491] (mem5
    ctx.calldata) G 1076)
    (hg : 1090 ≤ G)
    (k : ∀ s', Sh (unlockedWorld W ctx) s' [(G - 1090).toU256, ctx.caller.toU256, 0x0, 0xa0, 0x284,
    0xa0, 0x0, 0xa0, 0x48c89491]
      (mem5 ctx.calldata) G 1090 → Reach ⟨0x234b, ctx, s'⟩ P) :
    Reach ⟨0x2345, ctx, s⟩ P := by
  have hc := R.code
  refine h199.jumpdest hc (pc := 0x2345) (jumpAt_trie (by decide +kernel)) (by omega) 1077 rfl fun
    s200 h200 => ?_
  refine h200.bin hc (op := .sub) rfl (pc := 0x2346) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x284 (by decide +kernel) 1080 rfl fun s201 h201 => ?_
  refine h201.dup hc 1 (v := 0xa0) rfl (pc := 0x2347) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1083 rfl fun s202 h202 => ?_
  refine h202.dup hc 3 (v := 0x0) rfl (pc := 0x2348) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1086 rfl fun s203 h203 => ?_
  refine h203.caller hc (pc := 0x2349) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1088 rfl fun s204 h204 => ?_
  refine h204.gasop hc (pc := 0x234a) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1090 rfl fun s205 h205 => ?_
  exact k _ h205

/-! ### The `CALL` of the caller's `unlockCallback` -/

/-- **The child the `CALL` at pc `0x234b` opens**, for an account access priced `acc` (100 when
the caller is warm, 2600 when it is cold): a call of the frame's caller with no value, in a frame
as static as this one, on the 644 bytes at `0xa0` (the `unlockCallback(bytes)` call data), with
all but one sixty-fourth of what the access leaves of `G − 1090`; and this frame's checkpoint
(`callCheckpoint`), which has paid the grant and the access. -/
def callbackChild (ctx : CallContext) (W : World) (s : Frame.State) (G : Nat) (acc : Nat) :
    Frame :=
  ⟨callMessage ctx (except64th (G - 1090 - acc)) 0 ctx.recipient ctx.caller ctx.caller true false
      (Array.sliceD (mem5 ctx.calldata).data (U256.toNat 0xa0) (U256.toNat 0x284) 0)
      (W.state.get ctx.caller).code false,
    callCheckpoint s ctx.caller [0xa0, 0x48c89491] (except64th (G - 1090 - acc) + acc)
      [(U256.toNat 0xa0, U256.toNat 0x284), (U256.toNat 0xa0, U256.toNat 0x0)]⟩

/-- **The bounded grant**: whatever the access costs, the child gets at least
`except64th (G − 3690)`: `1090` of own code to the `CALL` and at most `2600` for the access. -/
theorem callbackChild_gas_ge {s : Frame.State} {G : Nat} {acc : Nat} (hacc : acc ≤ 2600) :
    except64th (G - 3690) ≤ (callbackChild ctx W s G acc).message.gas :=
  except64th_mono (by omega)

/-- The grant is no more than the frame had. -/
theorem callbackChild_gas_le {s : Frame.State} {G : Nat} {acc : Nat} :
    (callbackChild ctx W s G acc).message.gas ≤ G := by
  show except64th (G - 1090 - acc) ≤ G
  unfold except64th
  omega

/-- **The `CALL` step.** At pc `0x234b` with the operands the walk leaves, the caller's code not
a delegation designator, depth left and `3690 ≤ G < 2^256`: the step opens `callbackChild` for an
access price of at most `2600`. The requested gas is the `GAS` word, exactly `G − 1090`, which
covers what is left; the two windows are inside the 27 words of memory, so the extension is
free; no value moves, so neither the balance nor the static flag is tested. -/
theorem call_step {s : Frame.State} {G : Nat} (R : Req ctx)
    (hnd : getDelegatedCodeAddress (W.state.get ctx.caller).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (hG : G < 2 ^ 256)
    (h : Sh (unlockedWorld W ctx) s
      [(G - 1090).toU256, ctx.caller.toU256, 0x0, 0xa0, 0x284, 0xa0, 0x0, 0xa0, 0x48c89491]
      (mem5 ctx.calldata) G 1090)
    (hg : 3690 ≤ G) :
    ∃ acc, acc ≤ 2600 ∧ step ⟨0x234b, ctx, s⟩ = .ok (.spawn (callbackChild ctx W s G acc)
      ⟨.call (U256.toNat 0xa0) (U256.toNat 0x0), false⟩ 0x234c) := by
  obtain ⟨acc, hacc, hs⟩ := h.call_step (pc := 0x234b) R.code (nextAt_trie (by decide +kernel))
    R.fork
    (by rw [toAddress_toU256]; exact hnd) hdepth (by rw [mem5_size]; decide +kernel) (by omega) hG
  rw [toAddress_toU256] at hs
  exact ⟨acc, hacc, hs⟩

/-! ### From pc `0` to the child -/

/-- **From pc `0` to the `CALL` of the caller's `unlockCallback`, and through it: exactly 1090 gas
of own code, and a grant of at least `except64th (G − 3690)`.** A fresh frame of the deployed
pool manager (empty stack and memory) in world `W`, under a covered fork, not static, with no
value and depth left, whose call data reads as `Req` says and whose lock flag is zero
(`FlagClear`), with the caller's code not a delegation designator and `3690 ≤ G < 2^256` gas: the
frame reaches pc `0x234b` after 205 own steps with exactly `G − 1090` gas left, `1` written into
the lock flag (`unlockedWorld`), and the callback's call data in memory (`mem5`); and its next
step opens `callbackChild` for an access price `acc ≤ 2600`, whose grant is
`except64th (G − 1090 − acc)`, at least `except64th (G − 3690)` (`callbackChild_gas_ge`). -/
theorem to_callback_call {s : Frame.State} {G : Nat} (R : Req ctx) (hlock : FlagClear W ctx)
    (hnd : getDelegatedCodeAddress (W.state.get ctx.caller).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (h : Sh W s [] Memory.empty G 0) (hg : 3690 ≤ G)
    (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x234b ∧ r.context = ctx ∧
      Sh (unlockedWorld W ctx) r.state
        [(G - 1090).toU256, ctx.caller.toU256, 0x0, 0xa0, 0x284, 0xa0, 0x0, 0xa0, 0x48c89491]
        (mem5 ctx.calldata) G 1090 ∧
      ∃ acc, acc ≤ 2600 ∧ step r = .ok (.spawn (callbackChild ctx W r.state G acc)
        ⟨.call (U256.toNat 0xa0) (U256.toNat 0x0), false⟩ 0x234c) := by
  refine prologue R h (by omega) fun s1 h1 => ?_
  refine selector_read R h1 (by omega) fun s2 h2 => ?_
  refine dispatch_a R h2 (by omega) fun s3 h3 => ?_
  refine dispatch_b R h3 (by omega) fun s4 h4 => ?_
  refine dispatch_c R h4 (by omega) fun s5 h5 => ?_
  refine unlock_head R h5 (by omega) fun s6 h6 => ?_
  refine decode_bytes_a R h6 (by omega) fun s7 h7 => ?_
  refine decode_bytes_b R h7 (by omega) fun s8 h8 => ?_
  refine lock_test_and_set R hlock h8 (by omega) fun s9 h9 => ?_
  refine callback_head R h9 (by omega) fun s10 h10 => ?_
  refine encode_bytes_a R h10 (by omega) fun s11 h11 => ?_
  refine encode_bytes_b R h11 (by omega) fun s12 h12 => ?_
  refine call_operands R h12 (by omega) fun s13 h13 => ?_
  exact Reach.here ⟨rfl, rfl, h13, call_step R hnd hdepth hG h13 hg⟩

end Blanc.Lift.UniswapV4.PoolManager.GasUnlock
