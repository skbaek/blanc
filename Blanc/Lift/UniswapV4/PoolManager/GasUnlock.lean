import Blanc.Lift.GasWalk
import Blanc.Lift.GasWalkPriced
import Blanc.Lift.CallKeepRun
import Blanc.Lift.WordSigned
import Blanc.Lift.UniswapV4.PoolManager.CheckTrie
import Blanc.Lift.UniswapV4.PoolManager.ClearDelta
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Jaune.MessageCall.ResumeFacts
import Jaune.WordFacts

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

open Jaune Blanc.Lift Blanc.Chain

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
  fork : WalkRules ctx.block.fork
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
private theorem prologueWord {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (enoughData : U256.ltCheck ctx.calldata.length.toU256 4 = 0)
    (h0 : Sh W s [] Memory.empty G 0)
    (hg : 45 ≤ G)
    (k : ∀ s', Sh W s' [0xa0]
      mem0 G 45 → Reach ⟨0x12, ctx, s'⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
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
  refine h6r.bin hc (op := .lt) rfl (pc := 0x9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 enoughData 29 rfl fun s7 h7 => ?_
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

/-- The `unlock(bytes)` request reaches pc `0x12` with its free-memory pointer in 45 gas. -/
theorem prologue {s : Frame.State} {G : Nat} (R : Req ctx)
    (h0 : Sh W s [] Memory.empty G 0) (hg : 45 ≤ G)
    (k : ∀ s', Sh W s' [0xa0] mem0 G 45 → Reach ⟨0x12, ctx, s'⟩ P) :
    Reach ⟨0, ctx, s⟩ P :=
  prologueWord R.code (by rw [R.sizeWord]; decide +kernel) h0 hg k

/-- The selector read and the first comparison (pc `0x12` to `0x24`, 39 gas): the selector is
read off the call data's first word, and is not `0x00fdd58e`. -/
private theorem selectorFirstMiss {s : Frame.State} {G : Nat} {selector : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (read : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0) 32 0) >>> (U256.toNat 0xe0) = selector)
    (miss : U256.eqCheck 0xfdd58e selector = 0)
    (h10 : Sh W s [0xa0] mem0 G 45)
    (hg : 84 ≤ G)
    (k : ∀ s', Sh W s' [selector]
      mem0 G 84 → Reach ⟨0x24, ctx, s'⟩ P) :
    Reach ⟨0x12, ctx, s⟩ P := by
  have hop := forks_opcodes _ fork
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
  have h15 := h15r.top_eq read
  refine h15.swap hc 0 (S' := [0xa0, selector]) rfl (pc := 0x18) (nextAt_trie (by decide +kernel))
    (by omega) 60 rfl fun s16 h16 => ?_
  refine h16.dup hc 1 (v := selector) rfl (pc := 0x19) (nextAt_trie (by decide +kernel))
    (by omega) (of_decide_eq_true rfl) 63 rfl fun s17 h17 => ?_
  refine h17.push hc (pc := 0x1a) [0xfd, 0xd5, 0x8e] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xfdd58e 66 (by decide +kernel) rfl fun s18 h18 => ?_
  refine h18.bin hc (op := .eq) rfl (pc := 0x1e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 miss 69 rfl fun s19 h19 => ?_
  refine h19.push hc (pc := 0x1f) [0x2c, 0xd5] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2cd5 72 (by decide +kernel) rfl fun s20 h20 => ?_
  refine h20.jumpi_fall hc (pc := 0x22) (jumpAt_trie (by decide +kernel)) (by omega) 82 rfl fun s21
    h21 => ?_
  refine h21.pop hc (pc := 0x23) (nextAt_trie (by decide +kernel)) (by omega) 84 rfl fun s22 h22 =>
    ?_
  exact k _ h22

/-- The `unlock(bytes)` selector reaches the regular dispatch table at pc `0x24`. -/
theorem selector_read {s : Frame.State} {G : Nat} (R : Req ctx)
    (h10 : Sh W s [0xa0] mem0 G 45) (hg : 84 ≤ G)
    (k : ∀ s', Sh W s' [0x48c89491] mem0 G 84 → Reach ⟨0x24, ctx, s'⟩ P) :
    Reach ⟨0x12, ctx, s⟩ P :=
  selectorFirstMiss R.code R.fork R.sel (by decide +kernel) h10 hg k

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

/-! ### The `CALL` of the caller's `unlockCallback`, on a warm caller

The caller is the position manager, the transaction's recipient, which preparing the transaction
warms (EIP-2929); then the access costs `100` and the grant is exactly `except64th (G − 1190)`. -/

/-- **The child on a warm caller** gets exactly `except64th (G − 1190)`: `1090` of own code to the
`CALL` and `100` for the access. -/
theorem callbackChild_warm {s : Frame.State} {G : Nat} :
    (callbackChild ctx W s G 100).message.gas = except64th (G - 1190) := by
  show except64th (G - 1090 - 100) = _
  rw [Nat.sub_sub]

/-- **The grant on a warm caller**: at least `except64th (G − 1190)`. -/
theorem callbackChild_gas_ge_warm {s : Frame.State} {G : Nat} :
    except64th (G - 1190) ≤ (callbackChild ctx W s G 100).message.gas :=
  callbackChild_warm.ge

/-- **The `CALL` step on a warm caller.** As `call_step`, with the caller warm in the frame state
and `1190 ≤ G`: the step opens `callbackChild` at the warm access price, `100`. -/
theorem call_step_warm {s : Frame.State} {G : Nat} (R : Req ctx)
    (hnd : getDelegatedCodeAddress (W.state.get ctx.caller).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (hG : G < 2 ^ 256)
    (h : Sh (unlockedWorld W ctx) s
      [(G - 1090).toU256, ctx.caller.toU256, 0x0, 0xa0, 0x284, 0xa0, 0x0, 0xa0, 0x48c89491]
      (mem5 ctx.calldata) G 1090)
    (warm : ctx.caller ∈ s.accessedAddresses) (hg : 1190 ≤ G) :
    step ⟨0x234b, ctx, s⟩ = .ok (.spawn (callbackChild ctx W s G 100)
      ⟨.call (U256.toNat 0xa0) (U256.toNat 0x0), false⟩ 0x234c) := by
  have hs := h.call_step_warm (pc := 0x234b) R.code (nextAt_trie (by decide +kernel)) R.fork
    (by rw [toAddress_toU256]; exact hnd) hdepth (by rw [mem5_size]; decide +kernel)
    (by rw [toAddress_toU256]; exact warm) (by omega) hG
  rw [toAddress_toU256] at hs
  exact hs

/-- **From pc `0` to the `CALL` of the caller's `unlockCallback`, on a warm caller: exactly 1090
gas of own code, and a grant of exactly `except64th (G − 1190)`.** As `to_callback_call`, with
the caller warm where the frame starts and `1190 ≤ G < 2^256`: the frame reaches pc `0x234b` as
there, and its next step opens `callbackChild` at the warm access price, `100`
(`callbackChild_warm`). The 205 own steps make no call, so the caller is still warm at the
`CALL`. -/
theorem to_callback_call_warm {s : Frame.State} {G : Nat} (R : Req ctx) (hlock : FlagClear W ctx)
    (hnd : getDelegatedCodeAddress (W.state.get ctx.caller).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (h : Sh W s [] Memory.empty G 0)
    (warm : ctx.caller ∈ s.accessedAddresses) (hg : 1190 ≤ G) (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x234b ∧ r.context = ctx ∧
      Sh (unlockedWorld W ctx) r.state
        [(G - 1090).toU256, ctx.caller.toU256, 0x0, 0xa0, 0x284, 0xa0, 0x0, 0xa0, 0x48c89491]
        (mem5 ctx.calldata) G 1090 ∧
      step r = .ok (.spawn (callbackChild ctx W r.state G 100)
        ⟨.call (U256.toNat 0xa0) (U256.toNat 0x0), false⟩ 0x234c) := by
  have walk : Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x234b ∧ r.context = ctx ∧
      Sh (unlockedWorld W ctx) r.state
        [(G - 1090).toU256, ctx.caller.toU256, 0x0, 0xa0, 0x284, 0xa0, 0x0, 0xa0, 0x48c89491]
        (mem5 ctx.calldata) G 1090 := by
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
    exact Reach.here ⟨rfl, rfl, h13⟩
  refine (Reach.warmAddr walk warm).mono ?_
  rintro ⟨pc, c, st⟩ ⟨⟨hpc, hctx, hsh⟩, hot⟩
  dsimp only at hpc hctx hsh hot
  subst hpc hctx
  exact ⟨rfl, rfl, hsh, call_step_warm R hnd hdepth hG hsh hot hg⟩

/-- With the getter's exact ABI packet, the dispatcher reads its selector and
keeps the prologue's paid memory. -/
private theorem exttload_dispatchPrefix {ctx : CallContext} {s : Frame.State} {W : World}
    {G : Nat} {key : U256} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (packet : ctx.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    (initial : Sh W s [] Memory.empty G 0) (gas : 84 ≤ G)
    (k : ∀ t, Sh W t [0xf135baaa] mem0 G 84 → Reach ⟨0x24, ctx, t⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  have sizeWord : ctx.calldata.length.toU256 = (0x24 : U256) := by
    rw [packet, List.length_append, U256.length_toBytes]
    rfl
  have selNat : Blanc.Chain.calldataSelector ctx.calldata = 0xf135baaa := by
    unfold Blanc.Chain.calldataSelector
    rw [packet]
    have first : (([0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes) ++
        List.replicate 4 (0 : UInt8)).take 4 = [0xf1, 0x35, 0xba, 0xaa] := by
      rw [List.append_assoc, List.take_append_of_le_length (by decide)]
      rfl
    rw [first]
    decide +kernel
  have readSelector : Bytes.toU256 (ctx.calldata.sliceD (0 : U256).toNat 32 0) >>>
      (0xe0 : U256).toNat = (0xf135baaa : U256) :=
    calldataWord_shr_of_selector selNat (by decide)
  refine prologueWord hc (by rw [sizeWord]; decide +kernel) initial (by omega) fun _ h45 => ?_
  exact selectorFirstMiss hc fork readSelector (by decide +kernel) h45 gas k

/-- Check the deployed byte windows for one regular selector comparison. -/
private def selectorProbe (pc : Nat) (a b c d e f : UInt8) : Bool :=
  let dec := getOpT 15 codeTrie.bytes
  nextAtD dec pc (.plain (.dup 0)) &&
    nextAtD dec (pc + 1) (.push [a, b, c, d] (by change 4 ≤ 32; decide)) &&
    nextAtD dec (pc + 6) (.plain .eq) &&
    nextAtD dec (pc + 7) (.push [e, f] (by change 2 ≤ 32; decide)) &&
    jumpAtD dec (pc + 10) .jumpi

private theorem selectorProbe_ready {pc spent G : Nat} {a b c d e f : UInt8}
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {sel : U256}
    {P : Frame.Running → Prop}
    (checked : selectorProbe pc a b c d e f = true) (hc : ctx.code = code)
    (h : Sh W s [sel] m G spent) (gas : spent + 22 ≤ G)
    (k : ∀ t, Sh W t (Bytes.toU256 [e, f] :: (Bytes.toU256 [a, b, c, d]).eqCheck sel :: [sel])
      m G (spent + 12) → Reach ⟨pc + 10, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  simp only [selectorProbe, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨dupOp, selectorOp⟩, eqOp⟩, targetOp⟩, _⟩ := checked
  refine h.dup hc 0 (v := sel) rfl (pc := pc) (nextAt_trie dupOp)
    (by omega) (by change 1 < 1024; decide) (spent + 3) rfl fun _ h3 => ?_
  refine h3.push hc (pc := pc + 1) [a, b, c, d] (by change 4 ≤ 32; decide) (nextAt_trie selectorOp)
    (by intro h; cases h) (by omega) (by change 2 < 1024; decide)
    (Bytes.toU256 [a, b, c, d]) (spent + 6) rfl rfl fun _ h6 => ?_
  refine h6.binary hc (pc := pc + 6) (op := .eq) rfl (nextAt_trie eqOp)
    (by omega) (by change 1 < 1024; decide) (spent + 9) rfl fun _ h9 => ?_
  exact h9.push hc (pc := pc + 7) [e, f] (by change 2 ≤ 32; decide) (nextAt_trie targetOp)
    (by intro h; cases h) (by omega) (by change 2 < 1024; decide)
    (Bytes.toU256 [e, f]) (spent + 12) rfl rfl k

private theorem selectorProbe_miss {pc spent G : Nat} {a b c d e f : UInt8}
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory} {sel : U256}
    {P : Frame.Running → Prop}
    (checked : selectorProbe pc a b c d e f = true) (hc : ctx.code = code)
    (miss : Bytes.toU256 [a, b, c, d] ≠ sel)
    (h : Sh W s [sel] m G spent) (gas : spent + 22 ≤ G)
    (k : ∀ t, Sh W t [sel] m G (spent + 22) → Reach ⟨pc + 11, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have branch := checked
  simp only [selectorProbe, Bool.and_eq_true] at branch
  refine selectorProbe_ready checked hc h gas fun _ ready => ?_
  have zero := U256.eqCheck_eq_zero_iff.mpr miss
  exact (ready.stack_eq (by rw [zero])).jumpi_fall hc (pc := pc + 10)
    (jumpAt_trie branch.2) (by omega) (spent + 22) rfl k

private theorem selectorProbe_hit {pc spent G : Nat} {a b c d e f : UInt8}
    {ctx : CallContext} {s : Frame.State} {W : World} {m : Memory}
    {P : Frame.Running → Prop}
    (checked : selectorProbe pc a b c d e f = true) (hc : ctx.code = code)
    (dest : jumpdestOk code (Bytes.toU256 [e, f]).toNat = true)
    (h : Sh W s [Bytes.toU256 [a, b, c, d]] m G spent) (gas : spent + 22 ≤ G)
    (k : ∀ t, Sh W t [Bytes.toU256 [a, b, c, d]] m G (spent + 22) →
      Reach ⟨(Bytes.toU256 [e, f]).toNat, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have branch := checked
  simp only [selectorProbe, Bool.and_eq_true] at branch
  refine selectorProbe_ready checked hc h gas fun _ ready => ?_
  exact ready.jumpi_taken hc (pc := pc + 10) (jumpAt_trie branch.2)
    (U256.eqCheck_ne_zero_iff.mpr rfl) dest (by omega) _ (spent + 22) rfl rfl k

/-- The three-word ABI packet passed to the deployed PoolManager take entry. -/
def takePacket (currency recipient amount : U256) : Bytes :=
  [0x0b, 0x0d, 0x9c, 0x09] ++ currency.toBytes ++ recipient.toBytes ++ amount.toBytes

private theorem takePacket_size (currency recipient amount : U256) :
    (takePacket currency recipient amount).length = 100 := by
  simp only [takePacket, List.length_append, U256.length_toBytes]
  rfl

/-- The take's three words are read back from its packet. -/
theorem takePacket_inj {currency recipient amount currency' recipient' amount' : U256}
    (same : takePacket currency recipient amount = takePacket currency' recipient' amount') :
    currency = currency' ∧ recipient = recipient' ∧ amount = amount' := by
  unfold takePacket at same
  obtain ⟨front, amountBytes⟩ := List.append_inj same (by
    simp only [List.length_append, U256.length_toBytes])
  obtain ⟨head, recipientBytes⟩ := List.append_inj front (by
    simp only [List.length_append, U256.length_toBytes])
  obtain ⟨_, currencyBytes⟩ := List.append_inj head rfl
  exact ⟨by rw [← U256.toU256_toBytes currency, currencyBytes, U256.toU256_toBytes],
    by rw [← U256.toU256_toBytes recipient, recipientBytes, U256.toU256_toBytes],
    by rw [← U256.toU256_toBytes amount, amountBytes, U256.toU256_toBytes]⟩

private theorem takePacket_selector (currency recipient amount : U256) :
    Blanc.Chain.calldataSelector (takePacket currency recipient amount) = 0x0b0d9c09 := by
  unfold Blanc.Chain.calldataSelector takePacket
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.take_append_of_le_length (by decide : 4 ≤ ([0x0b, 0x0d, 0x9c, 0x09] : Bytes).length)]
  decide +kernel

/-- The real PoolManager dispatcher enters take in 150 gas and retains
the paid prologue memory. -/
theorem take_dispatch {ctx : CallContext} {s : Frame.State} {W : World}
    {G : Nat} {currency recipient amount : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (packet : ctx.calldata = takePacket currency recipient amount)
    (initial : Sh W s [] Memory.empty G 0) (gas : 150 ≤ G) :
    Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x2ae0 ∧ r.context = ctx ∧
      Sh W r.state [0x0b0d9c09] mem0 G 150 := by
  have enoughData : U256.ltCheck ctx.calldata.length.toU256 4 = 0 := by
    rw [packet, takePacket_size]
    decide +kernel
  have selector : Blanc.Chain.calldataSelector ctx.calldata = 0x0b0d9c09 :=
    by rw [packet]; exact takePacket_selector currency recipient amount
  have selectorRead : Bytes.toU256 (ctx.calldata.sliceD (0 : U256).toNat 32 0) >>>
      (0xe0 : U256).toNat = (0x0b0d9c09 : U256) :=
    calldataWord_shr_of_selector selector (by decide)
  refine prologueWord hc enoughData initial (by omega) fun _ h45 => ?_
  refine selectorFirstMiss hc fork selectorRead (by decide +kernel) h45 (by omega) fun _ h84 => ?_
  refine selectorProbe_miss (pc := 0x24) (a := 0x01) (b := 0xff) (c := 0xc9) (d := 0xa7)
    (e := 0x2c) (f := 0x16) (by decide +kernel) hc (by decide +kernel) h84 (by omega) fun _ h106 => ?_
  refine selectorProbe_miss (pc := 0x2f) (a := 0x09) (b := 0x5b) (c := 0xcd) (d := 0xb6)
    (e := 0x2b) (f := 0x6c) (by decide +kernel) hc (by decide +kernel) h106 (by omega) fun _ h128 => ?_
  exact selectorProbe_hit (pc := 0x3a) (a := 0x0b) (b := 0x0d) (c := 0x9c) (d := 0x09)
    (e := 0x2a) (f := 0xe0) (by decide +kernel) hc (by decide +kernel) h128 (by omega)
    (fun _ ready => Reach.here ⟨rfl, rfl, ready⟩)

/-- A fresh zero-value call carrying the take packet reaches the deployed
dispatcher branch with the child frame's own gas grant. -/
theorem take_callDispatch {f : Frame} {a : Address} {currency recipient amount : U256}
    (kind : f.message.kind = .call)
    (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code)
    (fork : WalkRules f.message.context.block.fork)
    (noValue : f.message.context.value = 0)
    (packet : f.message.context.calldata = takePacket currency recipient amount)
    (gas : 150 ≤ f.message.gas) :
    ∃ running, enter f = .run running ∧
      Reach running fun r => r.pc = 0x2ae0 ∧ r.context = f.message.context ∧
        Sh f.checkpoint.world r.state [0x0b0d9c09] mem0 f.message.gas 150 := by
  obtain ⟨⟨pc, context, state⟩, entered, atEntry, sameContext, initial⟩ :=
    enter_call_fresh kind noValue callee notPrecompile
  change pc = 0 at atEntry
  change context = f.message.context at sameContext
  subst pc
  subst context
  exact ⟨_, entered, take_dispatch hc fork packet initial gas⟩

private def takeAddressMask : U256 := 0xffffffffffffffffffffffffffffffffffffffff

/-- The two take address arguments use the same checked instruction sequence
with different calldata offsets. -/
private def takeAddressDecoder (pc : Nat) (off : UInt8) : Bool :=
  let table := getOpT 15 codeTrie.bytes
  jumpAtD table pc .jumpdest &&
    nextAtD table (pc + 1) (.push [off] (by change 1 ≤ 32; decide)) &&
    nextAtD table (pc + 3) (.plain .calldataload) &&
    nextAtD table (pc + 4) (.plain (.swap 0)) &&
    nextAtD table (pc + 5) (.push (List.replicate 20 0xff) (by decide)) &&
    nextAtD table (pc + 26) (.plain (.dup 2)) &&
    nextAtD table (pc + 27) (.plain .and) &&
    nextAtD table (pc + 28) (.plain (.dup 2)) &&
    nextAtD table (pc + 29) (.plain .sub) &&
    nextAtD table (pc + 30) (.push [0x03, 0x30] (by decide)) &&
    jumpAtD table (pc + 33) .jumpi &&
    jumpAtD table (pc + 34) .jump

private theorem take_readAddress {ctx : CallContext} {s : Frame.State} {W : World}
    {pc c G : Nat} {off : UInt8} {arg ret : U256} {S : List U256} {m : Memory}
    {P : Frame.Running → Prop}
    (checked : takeAddressDecoder pc off = true) (hc : ctx.code = code)
    (h : Sh W s (ret :: S) m G c)
    (word : Bytes.toU256 (ctx.calldata.sliceD (Bytes.toU256 [off]).toNat 32 0) = arg)
    (canonical : U256.and arg takeAddressMask = arg) (dest : jumpdestOk code ret.toNat = true)
    (gas : c + 46 ≤ G) (room : S.length + 5 < 1024)
    (k : ∀ t, Sh W t (arg :: S) m G (c + 46) → Reach ⟨ret.toNat, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  simp only [takeAddressDecoder, Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨entry, pushOff⟩, load⟩, swap⟩, pushMask⟩, dupArg⟩,
    maskArg⟩, dupMasked⟩, sub⟩, pushFail⟩, check⟩, jump⟩ := checked
  refine h.jumpdest hc (pc := pc) (jumpAt_trie entry) (by omega) (c + 1) rfl fun _ h1 => ?_
  refine h1.push hc (pc := pc + 1) [off] (by change 1 ≤ 32; decide) (nextAt_trie pushOff)
    (by intro h; cases h) (by omega) (by simp only [List.length_cons]; omega)
    (Bytes.toU256 [off]) (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.calldataload hc (pc := pc + 3) (nextAt_trie load)
    (by omega) (by simp only [List.length_cons]; omega) (c + 7) (by omega) fun _ h7 => ?_
  refine (h7.top_eq word).swap hc (pc := pc + 4) 0 (S' := ret :: arg :: S) rfl
    (nextAt_trie swap) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.push hc (pc := pc + 5) (List.replicate 20 0xff) (by decide) (nextAt_trie pushMask)
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    takeAddressMask (c + 13) (by decide +kernel) (by omega) fun _ h13 => ?_
  refine h13.dup hc (pc := pc + 26) 2 (v := arg) rfl (nextAt_trie dupArg)
    (by omega) (by simp only [List.length_cons]; omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.bin hc (pc := pc + 27) (op := .and) rfl (nextAt_trie maskArg)
    (by omega) (by simp only [List.length_cons]; omega) arg canonical
    (c + 19) (by omega) fun _ h19 => ?_
  refine h19.dup hc (pc := pc + 28) 2 (v := arg) rfl (nextAt_trie dupMasked)
    (by omega) (by simp only [List.length_cons]; omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.bin hc (pc := pc + 29) (op := .sub) rfl (nextAt_trie sub)
    (by omega) (by simp only [List.length_cons]; omega) 0 (U256.sub_self arg)
    (c + 25) (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := pc + 30) [0x03, 0x30] (by decide) (nextAt_trie pushFail)
    (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x0330 (c + 28) rfl (by omega) fun _ h28 => ?_
  refine h28.jumpi_fall hc (pc := pc + 33) (jumpAt_trie check)
    (by omega) (c + 38) (by omega) fun _ h38 => ?_
  exact h38.jump hc (pc := pc + 34) (jumpAt_trie jump) dest
    (by omega) ret.toNat (c + 46) rfl (by omega) k

private theorem takePacket_readWord (head suffix : Bytes) (word : U256) :
    Bytes.toU256 ((head ++ (word.toBytes ++ suffix)).sliceD head.length 32 0) = word := by
  have enough : 32 ≤ (word.toBytes ++ suffix).length := by
    rw [List.length_append, U256.length_toBytes]
    omega
  rw [List.sliceD, List.drop_left, List.takeD_eq_take _ enough,
    List.take_append_of_le_length (by rw [U256.length_toBytes]), ← U256.length_toBytes word,
    List.take_length, U256.toU256_toBytes]

/-- The take child decodes its two addresses and amount and passes the
deployed unlocked-manager test. This prefix preserves the child world. -/
theorem take_entryChecks {ctx : CallContext} {s : Frame.State} {W : World}
    {G : Nat} {currency recipient amount : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (packet : ctx.calldata = takePacket currency recipient amount)
    (canonicalCurrency : U256.and currency 0xffffffffffffffffffffffffffffffffffffffff = currency)
    (canonicalRecipient : U256.and recipient 0xffffffffffffffffffffffffffffffffffffffff = recipient)
    (noValue : ctx.value = 0) (unlocked : lockFlag W ctx ≠ 0)
    (h : Sh W s [0x0b0d9c09] mem0 G 150) (gas : 443 ≤ G) :
    Reach ⟨0x2ae0, ctx, s⟩ fun r => r.pc = 0x2b4b ∧ r.context = ctx ∧
      Sh W r.state [recipient, amount, currency, 0x0b0d9c09] mem0 G 443 := by
  let selector : Bytes := [0x0b, 0x0d, 0x9c, 0x09]
  let minusFour : U256 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc
  have sizeWord : ctx.calldata.length.toU256 = 0x64 := by
    rw [packet, takePacket_size]
    rfl
  have currencyWord : Bytes.toU256 (ctx.calldata.sliceD (Bytes.toU256 [0x04]).toNat 32 0) = currency := by
    rw [packet]
    exact takePacket_readWord selector (recipient.toBytes ++ amount.toBytes) currency
  have recipientWord : Bytes.toU256 (ctx.calldata.sliceD (Bytes.toU256 [0x24]).toNat 32 0) = recipient := by
    have index : (selector ++ currency.toBytes).length = (Bytes.toU256 [0x24]).toNat := by
      rw [List.length_append, U256.length_toBytes]
      decide +kernel
    have read := takePacket_readWord (selector ++ currency.toBytes) amount.toBytes recipient
    rw [index] at read
    rw [packet]
    simpa only [takePacket, selector, List.append_assoc] using read
  have amountWord : Bytes.toU256 (ctx.calldata.sliceD (0x44 : U256).toNat 32 0) = amount := by
    have index : (selector ++ currency.toBytes ++ recipient.toBytes).length = (0x44 : U256).toNat := by
      simp only [List.length_append, U256.length_toBytes]
      decide
    have read := takePacket_readWord (selector ++ currency.toBytes ++ recipient.toBytes) [] amount
    rw [index] at read
    rw [packet]
    simpa only [takePacket, selector, List.append_assoc, List.append_nil] using read
  refine h.jumpdest hc (pc := 0x2ae0) (jumpAt_trie (by decide +kernel))
    (by omega) 151 rfl fun _ h151 => ?_
  refine h151.callvalue hc (pc := 0x2ae1) (nextAt_trie (by decide +kernel))
    (by omega) (by decide) 153 rfl fun _ h153 => ?_
  refine (h153.top_eq noValue).push hc (pc := 0x2ae2) [0x03, 0x30] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by decide)
    0x0330 156 rfl rfl fun _ h156 => ?_
  refine h156.jumpi_fall hc (pc := 0x2ae5) (jumpAt_trie (by decide +kernel))
    (by omega) 166 rfl fun _ h166 => ?_
  refine h166.push hc (pc := 0x2ae6) [0x60] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by decide)
    0x60 169 rfl rfl fun _ h169 => ?_
  refine h169.push hc (pc := 0x2ae8)
    [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfc]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by decide)
    minusFour 172 rfl rfl fun _ h172 => ?_
  refine h172.calldatasize hc (pc := 0x2b09) (nextAt_trie (by decide +kernel))
    (by omega) (by decide) 174 rfl fun _ h174 => ?_
  refine (h174.top_eq sizeWord).bin hc (pc := 0x2b0a) (op := .add) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (by decide)
    0x60 (by decide +kernel) 177 rfl fun _ h177 => ?_
  refine h177.bin hc (pc := 0x2b0b) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by decide) 0 (by decide +kernel) 180 rfl fun _ h180 => ?_
  refine h180.push hc (pc := 0x2b0c) [0x03, 0x30] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by decide)
    0x0330 183 rfl rfl fun _ h183 => ?_
  refine h183.jumpi_fall hc (pc := 0x2b0f) (jumpAt_trie (by decide +kernel))
    (by omega) 193 rfl fun _ h193 => ?_
  refine h193.push hc (pc := 0x2b10) [0x2b, 0x17] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by decide)
    0x2b17 196 rfl rfl fun _ h196 => ?_
  refine h196.push hc (pc := 0x2b13) [0x2d, 0x3f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by decide)
    0x2d3f 199 rfl rfl fun _ h199 => ?_
  refine h199.jump hc (pc := 0x2b16) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2d3f 207 rfl rfl fun _ h207 => ?_
  refine take_readAddress (off := 0x04) (by decide +kernel) hc h207 currencyWord canonicalCurrency
    (by decide +kernel) (by omega) (by decide) fun _ h253 => ?_
  refine h253.jumpdest hc (pc := 0x2b17) (jumpAt_trie (by decide +kernel))
    (by omega) 254 rfl fun _ h254 => ?_
  refine h254.push hc (pc := 0x2b18) [0x2b, 0x1f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0x2b1f 257 rfl rfl fun _ h257 => ?_
  refine h257.push hc (pc := 0x2b1b) [0x2d, 0x62] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0x2d62 260 rfl rfl fun _ h260 => ?_
  refine h260.jump hc (pc := 0x2b1e) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2d62 268 rfl rfl fun _ h268 => ?_
  refine take_readAddress (off := 0x24) (by decide +kernel) hc h268 recipientWord canonicalRecipient
    (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; decide) fun _ h314 => ?_
  refine h314.jumpdest hc (pc := 0x2b1f) (jumpAt_trie (by decide +kernel))
    (by omega) 315 rfl fun _ h315 => ?_
  refine h315.push hc (pc := 0x2b20) [0x44] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0x44 318 rfl rfl fun _ h318 => ?_
  refine h318.calldataload hc (pc := 0x2b22) (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 321 rfl fun _ h321 => ?_
  refine (h321.top_eq amountWord).swap hc (pc := 0x2b23) 0
    (S' := [recipient, amount, currency, 0x0b0d9c09]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) 324 rfl fun _ h324 => ?_
  refine h324.push hc (pc := 0x2b24)
    [0xc0, 0x90, 0xfc, 0x46, 0x83, 0x62, 0x4c, 0xfc, 0x38, 0x84, 0xe9, 0xd8, 0xde, 0x5e, 0xca, 0x13,
      0x2f, 0x2d, 0x0e, 0xc0, 0x62, 0xaf, 0xf7, 0x5d, 0x43, 0xc0, 0x46, 0x5d, 0x5c, 0xee, 0xab, 0x23]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    unlockKey 327 rfl rfl fun _ h327 => ?_
  refine h327.tload hc (pc := 0x2b45) (nextAt_trie (by decide +kernel))
    (forks_access _ fork).1 (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    427 rfl fun _ h427 => ?_
  refine h427.un hc (pc := 0x2b46) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0 (U256.eqCheck_eq_zero_iff.mpr unlocked) 430 rfl fun _ h430 => ?_
  refine h430.push hc (pc := 0x2b47) [0x04, 0xd7] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide) 0x04d7 433 rfl rfl fun _ h433 => ?_
  exact h433.jumpi_fall hc (pc := 0x2b4a) (jumpAt_trie (by decide +kernel))
    (by omega) 443 rfl (fun _ ready => Reach.here ⟨rfl, rfl, ready⟩)

/-- A valid take amount passes the int128 cast and enters the deployed
transient accounting helper with its negated signed word. -/
theorem take_debitEntry {ctx : CallContext} {s : Frame.State} {W : World}
    {currency recipient amount : U256} {G : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s [recipient, amount, currency, 0x0b0d9c09] mem0 G 443)
    (fits : amount < (0x80000000000000000000000000000000 : U256)) (gas : 547 ≤ G) :
    let debit := U256.signextend 0xf (0 - U256.signextend 0xf amount)
    Reach ⟨0x2b4b, ctx, s⟩ fun r => r.pc = 0x30f0 ∧ r.context = ctx ∧
      Sh W r.state [currency, debit, ctx.caller.toU256, 0x2b67, currency, recipient, amount,
        0x0e2f, 0x0b0d9c09] mem0 G 547 := by
  let limit : U256 := 0x80000000000000000000000000000000
  let signed := U256.signextend 0xf amount
  let debit := U256.signextend 0xf (0 - signed)
  have push0 := (forks_opcodes _ fork).1
  refine h.push hc (pc := 0x2b4b) [0x0e, 0x2f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0x0e2f 446 rfl rfl fun _ h446 => ?_
  refine h446.swap hc (pc := 0x2b4e) 2 (S' := [currency, recipient, amount, 0x0e2f, 0x0b0d9c09]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) 449 rfl fun _ h449 => ?_
  refine h449.push hc (pc := 0x2b4f) [0x2b, 0x67] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0x2b67 452 rfl rfl fun _ h452 => ?_
  refine h452.push hc (pc := 0x2b52) [0x2b, 0x5a] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0x2b5a 455 rfl rfl fun _ h455 => ?_
  refine h455.dup hc (pc := 0x2b55) 4 (v := amount) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 458 rfl fun _ h458 => ?_
  refine h458.push hc (pc := 0x2b56) [0x30, 0xaa] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0x30aa 461 rfl rfl fun _ h461 => ?_
  refine h461.jump hc (pc := 0x2b59) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x30aa 469 rfl rfl fun _ h469 => ?_
  refine h469.jumpdest hc (pc := 0x30aa) (jumpAt_trie (by decide +kernel))
    (by omega) 470 rfl fun _ h470 => ?_
  refine h470.push hc (pc := 0x30ab)
    [0x80, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    limit 473 rfl rfl fun _ h473 => ?_
  refine h473.dup hc (pc := 0x30bc) 1 (v := amount) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 476 rfl fun _ h476 => ?_
  refine h476.bin hc (pc := 0x30bd) (op := .lt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    1 (by rw [U256.ltCheck, ite_eq_left fits]) 479 rfl fun _ h479 => ?_
  refine h479.un hc (pc := 0x30be) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    0 (by decide +kernel) 482 rfl fun _ h482 => ?_
  refine h482.push hc (pc := 0x30bf) [0x30, 0xc8] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0x30c8 485 rfl rfl fun _ h485 => ?_
  refine h485.jumpi_fall hc (pc := 0x30c2) (jumpAt_trie (by decide +kernel))
    (by omega) 495 rfl fun _ h495 => ?_
  refine h495.push hc (pc := 0x30c3) [0x0f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0xf 498 rfl rfl fun _ h498 => ?_
  refine h498.binLow hc (pc := 0x30c5) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    signed rfl 503 rfl fun _ h503 => ?_
  refine h503.swap hc (pc := 0x30c6) 0
    (S' := [0x2b5a, signed, 0x2b67, currency, recipient, amount, 0x0e2f, 0x0b0d9c09]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) 506 rfl fun _ h506 => ?_
  refine h506.jump hc (pc := 0x30c7) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2b5a 514 rfl rfl fun _ h514 => ?_
  refine h514.jumpdest hc (pc := 0x2b5a) (jumpAt_trie (by decide +kernel))
    (by omega) 515 rfl fun _ h515 => ?_
  refine h515.push0 hc (pc := 0x2b5b) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 517 rfl fun _ h517 => ?_
  refine h517.bin hc (pc := 0x2b5c) (op := .sub) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    (0 - signed) rfl 520 rfl fun _ h520 => ?_
  refine h520.push hc (pc := 0x2b5d) [0x0f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0xf 523 rfl rfl fun _ h523 => ?_
  refine h523.binLow hc (pc := 0x2b5f) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide)
    debit rfl 528 rfl fun _ h528 => ?_
  refine h528.caller hc (pc := 0x2b60) (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 530 rfl fun _ h530 => ?_
  refine h530.swap hc (pc := 0x2b61) 0
    (S' := [debit, ctx.caller.toU256, 0x2b67, currency, recipient, amount, 0x0e2f, 0x0b0d9c09]) rfl
    (nextAt_trie (by decide +kernel)) (by omega) 533 rfl fun _ h533 => ?_
  refine h533.dup hc (pc := 0x2b62) 3 (v := currency) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons, List.length_nil]; decide) 536 rfl fun _ h536 => ?_
  refine h536.push hc (pc := 0x2b63) [0x30, 0xf0] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
    0x30f0 539 rfl rfl fun _ h539 => ?_
  exact h539.jump hc (pc := 0x2b66) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x30f0 547 rfl rfl (fun _ ready => Reach.here ⟨rfl, rfl, ready⟩)

/-- The actual take child enters the transient debit routine, with the
fresh call's world and exactly 547 gas charged to the child grant. -/
theorem take_callDebitEntry {f : Frame} {a : Address} {currency recipient amount : U256}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code)
    (fork : WalkRules f.message.context.block.fork)
    (noValue : f.message.context.value = 0)
    (packet : f.message.context.calldata = takePacket currency recipient amount)
    (canonicalCurrency : U256.and currency 0xffffffffffffffffffffffffffffffffffffffff = currency)
    (canonicalRecipient : U256.and recipient 0xffffffffffffffffffffffffffffffffffffffff = recipient)
    (unlocked : lockFlag f.checkpoint.world f.message.context ≠ 0)
    (fits : amount < (0x80000000000000000000000000000000 : U256)) (gas : 547 ≤ f.message.gas) :
    let debit := U256.signextend 0xf (0 - U256.signextend 0xf amount)
    ∃ running, enter f = .run running ∧
      Reach running fun r => r.pc = 0x30f0 ∧ r.context = f.message.context ∧
        Sh f.checkpoint.world r.state
          [currency, debit, f.message.context.caller.toU256, 0x2b67, currency, recipient, amount,
            0x0e2f, 0x0b0d9c09] mem0 f.message.gas 547 := by
  obtain ⟨running, entered, dispatched⟩ :=
    take_callDispatch kind callee notPrecompile hc fork noValue packet (by omega)
  refine ⟨running, entered, dispatched.trans ?_⟩
  rintro ⟨pc, context, state⟩ ⟨atTake, sameContext, ready⟩
  change pc = 0x2ae0 at atTake
  change context = f.message.context at sameContext
  subst pc
  subst context
  refine (take_entryChecks hc fork packet canonicalCurrency canonicalRecipient noValue unlocked
    ready (by omega)).trans ?_
  rintro ⟨pc, context, state⟩ ⟨atAmount, sameContext, ready⟩
  change pc = 0x2b4b at atAmount
  change context = f.message.context at sameContext
  subst pc
  subst context
  exact take_debitEntry hc fork ready fits gas

/-- Hash the account-delta mapping key in two already-paid scratch words. -/
theorem accountDelta_keyWalk {ctx : CallContext} {s : Frame.State} {W : World}
    {currency target debit ret : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency :: debit :: target :: ret :: S) m G c)
    (nonzero : U256.signextend 0xf debit ≠ 0)
    (aligned : 32 ∣ m.size) (paid : 64 ≤ m.size) (gas : c + 130 ≤ G) (room : S.length + 12 < 1024) :
    let words := (m.write 0 (U256.and target mask160).toBytes).write 0x20
      (U256.and currency mask160).toBytes
    Reach ⟨0x30f0, ctx, s⟩ fun r => r.pc = 0x3126 ∧ r.context = ctx ∧ words.size = m.size ∧
      words.wordAt 0x40 = m.wordAt 0x40 ∧
      Sh W r.state (deltaSlotU256 target currency :: U256.signextend 0xf debit :: ret :: S)
        words G (c + 130) := by
  let signed := U256.signextend 0xf debit
  let addressWord := U256.and target mask160
  let currencyWord := U256.and currency mask160
  let first := m.write 0 addressWord.toBytes
  let words := first.write 0x20 currencyWord.toBytes
  have push0 := (forks_opcodes _ fork).1
  have rounded : 32 * ceilDiv m.size 32 = m.size := by
    obtain ⟨n, size⟩ := aligned
    rw [size, show 32 * n = n * 32 from Nat.mul_comm 32 n, ceilDiv_mul_self (by decide)]
    exact Nat.mul_comm _ _
  have inside (i n : Nat) (bound : i + n ≤ m.size) :
      memorySizeAfterAccess m.size i n = m.size := by
    have le := ceilDiv_le_ceilDiv_right bound (by decide : 32 ≠ 0)
    simp only [memorySizeAfterAccess, Nat.max_eq_left le, rounded, ite_self]
  have insideFirst : memorySizeAfterAccess m.size 0 32 = m.size := inside 0 32 (by omega)
  have insideSecond : memorySizeAfterAccess m.size 0x20 32 = m.size := inside 0x20 32 (by omega)
  have firstSize : first.size = m.size := (size_mstore rfl aligned 0 addressWord).trans insideFirst
  have wordsSize : words.size = m.size := (size_mstore firstSize aligned 0x20 currencyWord).trans insideSecond
  have free : words.wordAt 0x40 = m.wordAt 0x40 :=
    (wordAt_mstore_ne first 0x40 0x20 currencyWord (Or.inl (by decide))).trans
      (wordAt_mstore_ne m 0x40 0 addressWord (Or.inl (by decide)))
  have storeAddress : Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses m.size [(0, 32)]) -
      calculateMemoryGasCost m.size) = 3 := by simp only [memorySizeAfterAccesses, insideFirst, Nat.sub_self]; decide
  have storeCurrency : Gas.veryLow + (
      calculateMemoryGasCost (memorySizeAfterAccesses first.size [(0x20, 32)]) -
        calculateMemoryGasCost first.size) = 3 := by simp only [memorySizeAfterAccesses, firstSize, insideSecond, Nat.sub_self]; decide
  have hashInside : memorySizeAfterAccess words.size 0 0x40 = words.size := by rw [wordsSize]; exact inside 0 0x40 (by omega)
  have firstWord : words.wordAt 0 = addressWord :=
    (wordAt_mstore_ne first 0 0x20 currencyWord (Or.inr (by decide))).trans
      (wordAt_mstore m 0 addressWord)
  have slot : keccakBytes (Array.sliceD words.data 0 0x40 0) = deltaSlotU256 target currency :=
    twoWords_window words 0 addressWord currencyWord firstWord (wordAt_mstore first 0x20 currencyWord)
  refine h.jumpdest hc (pc := 0x30f0) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 1) rfl fun _ h1 => ?_
  refine h1.swap hc (pc := 0x30f1) 1 (S' := target :: debit :: currency :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.swap hc (pc := 0x30f2) 0 (S' := debit :: target :: currency :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.push hc (pc := 0x30f3) [0x0f] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x0f (c + 10) rfl (by omega) fun _ h10 => ?_
  refine h10.binLow hc (pc := 0x30f5) (op := .signextend) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) signed rfl (c + 15) (by omega) fun _ h15 => ?_
  refine h15.swap hc (pc := 0x30f6) 1 (S' := currency :: target :: signed :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 18) (by omega) fun _ h18 => ?_
  refine h18.dup hc (pc := 0x30f7) 2 (v := signed) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 21) (by omega) fun _ h21 => ?_
  refine h21.un hc (pc := 0x30f8) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    0 (U256.eqCheck_eq_zero_iff.mpr nonzero) (c + 24) (by omega) fun _ h24 => ?_
  refine h24.push hc (pc := 0x30f9) [0x31, 0xf3] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x31f3 (c + 27) rfl (by omega) fun _ h27 => ?_
  refine h27.jumpi_fall hc (pc := 0x30fc) (jumpAt_trie (by decide +kernel))
    (by omega) (c + 37) (by omega) fun _ h37 => ?_
  refine h37.push hc (pc := 0x30fd) [0x31, 0x26] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x3126 (c + 40) rfl (by omega) fun _ h40 => ?_
  refine h40.swap hc (pc := 0x3100) 1 (S' := target :: currency :: 0x3126 :: signed :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 43) (by omega) fun _ h43 => ?_
  refine h43.swap hc (pc := 0x3101) 0 (S' := currency :: target :: 0x3126 :: signed :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 46) (by omega) fun _ h46 => ?_
  refine h46.push hc (pc := 0x3102) (List.replicate 20 0xff) (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    mask160 (c + 49) (by decide +kernel) (by omega) fun _ h49 => ?_
  refine h49.dup hc (pc := 0x3117) 0 (v := mask160) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 52) (by omega) fun _ h52 => ?_
  refine h52.swap hc (pc := 0x3118) 2
    (S' := target :: mask160 :: currency :: mask160 :: 0x3126 :: signed :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 55) (by omega) fun _ h55 => ?_
  refine h55.bin hc (pc := 0x3119) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    addressWord rfl (c + 58) (by omega) fun _ h58 => ?_
  refine h58.push0 hc (pc := 0x311a) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 60) (by omega) fun _ h60 => ?_
  refine h60.mstore hc (pc := 0x311b) (nextAt_trie (by decide +kernel))
    storeAddress (by omega) (c + 63) (by omega) fun _ h63 => ?_
  refine h63.bin hc (pc := 0x311c) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega)
    currencyWord rfl (c + 66) (by omega) fun _ h66 => ?_
  refine h66.push hc (pc := 0x311d) [0x20] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 69) rfl (by omega) fun _ h69 => ?_
  refine h69.mstore hc (pc := 0x311f) (nextAt_trie (by decide +kernel))
    storeCurrency (by omega) (c + 72) (by omega) fun _ h72 => ?_
  refine h72.push hc (pc := 0x3120) [0x40] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 75) rfl (by omega) fun _ h75 => ?_
  refine h75.push0 hc (pc := 0x3122) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 77) (by omega) fun _ h77 => ?_
  refine h77.keccak hc (pc := 0x3123) (nextAt_trie (by decide +kernel)) (k := 42) hashInside (by decide)
    (by omega) (by simp only [List.length_cons]; omega)
    (deltaSlotU256 target currency) slot (c + 119) (by omega) fun _ h119 => ?_
  refine h119.swap hc (pc := 0x3124) 0
    (S' := 0x3126 :: deltaSlotU256 target currency :: signed :: ret :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 122) (by omega) fun _ h122 => ?_
  exact h122.jump hc (pc := 0x3125) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3126 (c + 130) rfl (by omega)
    (fun _ ready => Reach.here ⟨rfl, rfl, wordsSize, free, ready⟩)

/-- The take path uses the account-delta key walk with its 96-byte memory. -/
theorem take_debitKey {ctx : CallContext} {s : Frame.State} {W : World}
    {currency target debit ret : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency :: debit :: target :: ret :: S) m G c)
    (nonzero : U256.signextend 0xf debit ≠ 0)
    (size : m.size = 96) (gas : c + 130 ≤ G) (room : S.length + 12 < 1024) :
    let words := (m.write 0 (U256.and target mask160).toBytes).write 0x20
      (U256.and currency mask160).toBytes
    Reach ⟨0x30f0, ctx, s⟩ fun r => r.pc = 0x3126 ∧ r.context = ctx ∧ words.size = 96 ∧
      words.wordAt 0x40 = m.wordAt 0x40 ∧
      Sh W r.state (deltaSlotU256 target currency :: U256.signextend 0xf debit :: ret :: S)
        words G (c + 130) := by
  have aligned : 32 ∣ m.size := size.symm ▸ (by decide : 32 ∣ 96)
  have paid : 64 ≤ m.size := size.symm ▸ (by decide : 64 ≤ 96)
  obtain ⟨t, run, pc, context, wordsSize, free, ready⟩ :=
    accountDelta_keyWalk hc fork h nonzero aligned paid gas room
  exact ⟨t, run, pc, context, wordsSize.trans size, free, ready⟩

/-- The accounting routine's signed sum under its deployed overflow guard at `0x3b29`. -/
theorem accountDelta_sum_walk {ctx : CallContext} {W : World} {P : Frame.Running → Prop}
    {s : Frame.State} {m : Memory} {G c : Nat}
    {old delta : U256} {S : List U256} (hc : ctx.code = code)
    (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (old :: delta :: 0x3132 :: S) m G c)
    (sameFlag : U256.sltCheck old 0 = U256.sltCheck (old + delta) delta)
    (gas : c + 84 ≤ G) (room : S.length + 8 < 1024)
    (k : ∀ t, Sh W t ((old + delta) :: S) m G (c + 84) → Reach ⟨0x3132, ctx, t⟩ P) :
    Reach ⟨0x3b29, ctx, s⟩ P := by
  let sum := old + delta
  let flag := U256.sltCheck old 0
  have flagValues : flag = 0 ∨ flag = 1 := by
    unfold flag U256.sltCheck
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  have guardBits : flag.and (U256.eqCheck flag 0) = 0 ∧ (U256.eqCheck flag 0).and flag = 0 := by
    rcases flagValues with bits | bits
    · rw [bits]
      decide
    · rw [bits]
      decide
  refine h.jumpdest hc (pc := 0x3b29) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x3b2a) 1 (S' := 0x3132 :: delta :: old :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.swap hc (pc := 0x3b2b) 0 (S' := delta :: 0x3132 :: old :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x3b2c) 1 (S' := old :: 0x3132 :: delta :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.push0 hc (pc := 0x3b2d) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 12) (by omega) fun _ h12 => ?_
  refine h12.dup hc (pc := 0x3b2e) 3 (v := delta) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 15) (by omega) fun _ h15 => ?_
  refine h15.dup hc (pc := 0x3b2f) 2 (v := old) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 18) (by omega) fun _ h18 => ?_
  refine h18.bin hc (pc := 0x3b30) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) sum rfl (c + 21) (by omega) fun _ h21 => ?_
  refine h21.swap hc (pc := 0x3b31) 3 (S' := delta :: 0 :: old :: 0x3132 :: sum :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 24) (by omega) fun _ h24 => ?_
  refine h24.dup hc (pc := 0x3b32) 4 (v := sum) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 27) (by omega) fun _ h27 => ?_
  refine h27.bin hc (pc := 0x3b33) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) flag sameFlag.symm (c + 30) (by omega) fun _ h30 => ?_
  refine h30.swap hc (pc := 0x3b34) 1 (S' := old :: 0 :: flag :: 0x3132 :: sum :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 33) (by omega) fun _ h33 => ?_
  refine h33.bin hc (pc := 0x3b35) (op := .slt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) flag rfl (c + 36) (by omega) fun _ h36 => ?_
  refine h36.swap hc (pc := 0x3b36) 0 (S' := flag :: flag :: 0x3132 :: sum :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 39) (by omega) fun _ h39 => ?_
  refine h39.dup hc (pc := 0x3b37) 0 (v := flag) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 42) (by omega) fun _ h42 => ?_
  refine h42.un hc (pc := 0x3b38) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (U256.eqCheck flag 0) rfl (c + 45) (by omega) fun _ h45 => ?_
  refine h45.dup hc (pc := 0x3b39) 2 (v := flag) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 48) (by omega) fun _ h48 => ?_
  refine h48.bin hc (pc := 0x3b3a) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 guardBits.1 (c + 51) (by omega) fun _ h51 => ?_
  refine h51.swap hc (pc := 0x3b3b) 1 (S' := flag :: flag :: 0 :: 0x3132 :: sum :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 54) (by omega) fun _ h54 => ?_
  refine h54.un hc (pc := 0x3b3c) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (U256.eqCheck flag 0) rfl (c + 57) (by omega) fun _ h57 => ?_
  refine h57.bin hc (pc := 0x3b3d) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 guardBits.2 (c + 60) (by omega) fun _ h60 => ?_
  refine h60.bin hc (pc := 0x3b3e) (op := .or) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0 (by decide +kernel) (c + 63) (by omega) fun _ h63 => ?_
  refine h63.push hc (pc := 0x3b3f) [0x1d, 0x94]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x1d94 (c + 66) rfl (by omega) fun _ h66 => ?_
  refine h66.jumpi_fall hc (pc := 0x3b42) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 76) (by omega) fun _ h76 => ?_
  refine h76.jump hc (pc := 0x3b43) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3132 (c + 84) rfl (by omega) fun _ h84 => ?_
  exact k _ h84

/-- The signed sum guard accepts a full debit of the positive stored
credit and returns zero, leaving the old amount for the count update. -/
private theorem take_checkedDebitSum {ctx : CallContext} {s : Frame.State} {W : World}
    {key amount : U256} {S : List U256} {m : Memory} {G c : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (push0 : ctx.block.rules.opcodes.push0 = true)
    (h : Sh W s (amount :: (0 - amount) :: 0x3132 :: key :: amount :: 0x2b67 :: S) m G (c + 124))
    (negativeDebit : U256.sltCheck 0 (0 - amount) = 0)
    (nonnegativeAmount : U256.sltCheck amount 0 = 0)
    (gas : c + 208 ≤ G) (room : S.length + 14 < 1024)
    (k : ∀ t, Sh W t (0 :: key :: amount :: 0x2b67 :: S) m G (c + 208) →
      Reach ⟨0x3132, ctx, t⟩ P) :
    Reach ⟨0x3b29, ctx, s⟩ P := by
  let debit : U256 := 0 - amount
  have sumZero : amount + debit = 0 := by
    rw [U256.add_comm]
    exact U256.sub_add_cancel
  have guard : amount.sltCheck 0 = (amount + debit).sltCheck debit := by
    rw [sumZero, nonnegativeAmount, negativeDebit]
  refine accountDelta_sum_walk hc push0 h guard (by omega)
    (by simp only [List.length_cons]; omega) fun t done => ?_
  exact k t ((done.top_eq sumZero).regas (G' := G) (c' := c + 208) (by omega) (by omega))

/-- Transient writes performed when a take consumes the full positive credit. -/
def takePostedWorld (W : World) (recipient : Address) (key : U256) : World :=
  tstoreWorld (tstoreWorld W recipient key 0) recipient countSlotU256
    ((W.transientStorage.getD recipient .empty).get countSlotU256 + U256.max)

private theorem take_postedRow (W : World) (a : Address) (key value : U256) :
    ((tstoreWorld W a key value).transientStorage.getD a .empty) =
      (W.transientStorage.getD a .empty).set key value := by
  change (W.transientStorage.setStorageValue a key value).getD a .empty = _
  unfold TransientStorage.setStorageValue
  rw [Std.TreeMap.getD_eq_getD_getElem?, TransientStorage.getElem?_set, ite_eq_left rfl]
  split
  · rename_i empty
    exact (Std.TreeMap.eq_empty_iff_isEmpty.mpr empty).symm
  · rfl

/-- The posted credit is zero and the count is decremented at its distinct slot. -/
theorem takePostedWorld_words (W : World) (recipient : Address) {key : U256}
    (distinct : key ≠ countSlotU256) :
    let row := (takePostedWorld W recipient key).transientStorage.getD recipient .empty
    row.get key = 0 ∧
      row.get countSlotU256 = (W.transientStorage.getD recipient .empty).get countSlotU256 + U256.max := by
  dsimp only [takePostedWorld]
  rw [take_postedRow, take_postedRow, Storage.get_set_ne _ distinct.symm,
    Storage.get_set_self, Storage.get_set_self]
  exact ⟨rfl, rfl⟩

/-- A full-credit take leaves any other slot except the count untouched. -/
theorem takePostedWorld_otherWord (W : World) (manager : Address) {key slot : U256}
    (distinct : key ≠ slot) (notCount : slot ≠ countSlotU256) :
    ((takePostedWorld W manager key).transientStorage.getD manager .empty).get slot =
      (W.transientStorage.getD manager .empty).get slot := by
  unfold takePostedWorld
  rw [take_postedRow, Storage.get_set_ne _ notCount.symm,
    take_postedRow, Storage.get_set_ne _ distinct]

/-- A credit of an empty delta slot modifies the count exactly when it writes
   a nonzero credit. The count load reads the world after writing that credit. -/
theorem creditEmptySlot_words (W : World) (manager : Address) {key delta : U256}
    (distinct : key ≠ countSlotU256)
    (empty : (W.transientStorage.getD manager .empty).get key = 0) :
    let credited := tstoreWorld W manager key delta
    let count := (credited.transientStorage.getD manager .empty).get countSlotU256
    let posted := if delta = 0 then W else tstoreWorld credited manager countSlotU256 (count + 1)
    let row := posted.transientStorage.getD manager .empty
    row.get key = delta ∧
      row.get countSlotU256 = (W.transientStorage.getD manager .empty).get countSlotU256 +
        (if delta = 0 then 0 else 1) ∧
      ∀ slot, slot ≠ key → slot ≠ countSlotU256 →
        row.get slot = (W.transientStorage.getD manager .empty).get slot := by
  dsimp only
  by_cases zero : delta = 0
  · simp only [ite_eq_left zero, U256.add_zero]
    exact ⟨empty.trans zero.symm, True.intro, fun _ _ _ => True.intro⟩
  · simp only [ite_eq_right zero]
    have countUnchanged : ((tstoreWorld W manager key delta).transientStorage.getD manager .empty).get
        countSlotU256 = (W.transientStorage.getD manager .empty).get countSlotU256 := by
      rw [take_postedRow, Storage.get_set_ne _ distinct]
    refine ⟨?_, ?_, ?_⟩
    · rw [take_postedRow, Storage.get_set_ne _ distinct.symm, take_postedRow, Storage.get_set_self]
    · rw [take_postedRow, Storage.get_set_self, countUnchanged]
    · intro slot notKey notCount
      rw [take_postedRow, Storage.get_set_ne _ notCount.symm,
        take_postedRow, Storage.get_set_ne _ notKey.symm]

/-- Debit the full positive credit and decrement the nonzero delta count.
The deployed take reaches its transfer helper with the two writes applied. -/
theorem take_postExactCredit {ctx : CallContext} {s : Frame.State} {W : World}
    {key amount : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork) (notStatic : ctx.isStatic = false)
    (h : Sh W s (key :: (0 - amount) :: 0x2b67 :: S) m G c)
    (credit : (W.transientStorage.getD ctx.recipient .empty).get key = amount)
    (fits : amount.toNat < 2 ^ 127) (distinct : key ≠ countSlotU256)
    (gas : c + 563 ≤ G) (room : S.length + 14 < 1024) :
    Reach ⟨0x3126, ctx, s⟩ fun r => r.pc = 0x31f8 ∧ r.context = ctx ∧
      Sh (takePostedWorld W ctx.recipient key) r.state S m G (c + 563) := by
  let debit : U256 := 0 - amount
  have push0 := (forks_opcodes _ fork).1
  have transient := (forks_access _ fork).1
  have amountSigned : amount.toInt = (amount.toNat : Int) := by
    unfold U256.toInt
    rw [ite_eq_left (by omega)]
  have debitSigned : debit.toInt = -(amount.toNat : Int) := by
    rw [show debit = 0 - amount from rfl, Blanc.Lift.WordBits.U256.toInt_sub,
      show (0 : U256).toInt = 0 from rfl, amountSigned, Int.zero_sub]
    apply Int.bmod_eq_of_le <;> omega
  have negativeDebit : U256.sltCheck 0 debit = 0 := U256.sltCheck_eq_zero_iff.mpr (by
    rw [show (0 : U256).toInt = 0 from rfl, debitSigned]
    omega)
  have nonnegativeAmount : U256.sltCheck amount 0 = 0 := U256.sltCheck_eq_zero_iff.mpr (by
    rw [show (0 : U256).toInt = 0 from rfl, amountSigned]
    omega)
  let cleared := tstoreWorld W ctx.recipient key 0
  let oldCount := (W.transientStorage.getD ctx.recipient .empty).get countSlotU256
  let newCount := oldCount + U256.max
  have readCount : (cleared.transientStorage.getD ctx.recipient .empty).get countSlotU256 =
      oldCount := by
    rw [take_postedRow, Storage.get_set_ne _ distinct]
  refine h.jumpdest hc (pc := 0x3126) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.push hc (pc := 0x3127) [0x31, 0x32]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x3132 (c + 4) rfl (by omega) fun _ h4 => ?_
  refine h4.dup hc (pc := 0x312a) 1 (v := key) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.tload hc (pc := 0x312b) (nextAt_trie (by decide +kernel)) transient
    (by omega) (by simp only [List.length_cons]; omega) (c + 107) (by omega) fun _ h107 => ?_
  refine (h107.top_eq credit).swap hc (pc := 0x312c) 2 (S' := debit :: 0x3132 :: key :: amount :: 0x2b67 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 110) (by omega) fun _ h110 => ?_
  refine h110.dup hc (pc := 0x312d) 3 (v := amount) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 113) (by omega) fun _ h113 => ?_
  refine h113.push hc (pc := 0x312e) [0x3b, 0x29]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x3b29 (c + 116) rfl (by omega) fun _ h116 => ?_
  refine h116.jump hc (pc := 0x3131) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x3b29 (c + 124) rfl (by omega) fun _ h124 => ?_
  refine take_checkedDebitSum hc push0 h124 negativeDebit nonnegativeAmount
    (by omega) room fun _ h208 => ?_
  refine h208.jumpdest hc (pc := 0x3132) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 209) (by omega) fun _ h209 => ?_
  refine h209.dup hc (pc := 0x3133) 0 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 212) (by omega) fun _ h212 => ?_
  refine h212.swap hc (pc := 0x3134) 1 (S' := key :: 0 :: 0 :: amount :: 0x2b67 :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 215) (by omega) fun _ h215 => ?_
  refine h215.tstore hc (pc := 0x3135) (nextAt_trie (by decide +kernel)) transient notStatic
    (by omega) (c + 315) (by omega) fun _ h315 => ?_
  refine h315.push hc (pc := 0x3136) [0x31, 0xa3]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x31a3 (c + 318) rfl (by omega) fun _ h318 => ?_
  refine h318.jumpi_fall hc (pc := 0x3139) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 328) (by omega) fun _ h328 => ?_
  refine h328.pop hc (pc := 0x313a) (nextAt_trie (by decide +kernel)) (by omega) (c + 330) (by omega) fun _ h330 => ?_
  refine h330.push hc (pc := 0x313b) (List.replicate 32 0xff)
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    U256.max (c + 333) (by decide +kernel) (by omega) fun _ h333 => ?_
  refine h333.push hc (pc := 0x315c) [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8, 0x7b, 0x71, 0x25, 0xa4, 0x4c, 0x58,
      0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51, 0xcf, 0xd7, 0x87, 0x29, 0xc5, 0xd9, 0x9a, 0x0b]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    countSlotU256 (c + 336) (by decide +kernel) (by omega) fun _ h336 => ?_
  refine h336.tload hc (pc := 0x317d) (nextAt_trie (by decide +kernel)) transient
    (by omega) (by simp only [List.length_cons]; omega) (c + 436) (by omega) fun _ h436 => ?_
  refine (h436.top_eq readCount).bin hc (pc := 0x317e) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) newCount rfl (c + 439) (by omega) fun _ h439 => ?_
  refine h439.push hc (pc := 0x317f) [0x7d, 0x4b, 0x31, 0x64, 0xc6, 0xe4, 0x5b, 0x97, 0xe7, 0xd8, 0x7b, 0x71, 0x25, 0xa4, 0x4c, 0x58,
      0x28, 0xd0, 0x05, 0xaf, 0x88, 0xf9, 0xd7, 0x51, 0xcf, 0xd7, 0x87, 0x29, 0xc5, 0xd9, 0x9a, 0x0b]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    countSlotU256 (c + 442) (by decide +kernel) (by omega) fun _ h442 => ?_
  refine h442.tstore hc (pc := 0x31a0) (nextAt_trie (by decide +kernel)) transient notStatic
    (by omega) (c + 542) (by omega) fun _ h542 => ?_
  refine h542.jumpdest hc (pc := 0x31a1) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 543) (by omega) fun _ h543 => ?_
  refine h543.jump hc (pc := 0x31a2) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x2b67 (c + 551) rfl (by omega) fun _ h551 => ?_
  refine h551.jumpdest hc (pc := 0x2b67) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 552) (by omega) fun _ h552 => ?_
  refine h552.push hc (pc := 0x2b68) [0x31, 0xf8]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by omega)
    0x31f8 (c + 555) rfl (by omega) fun _ h555 => ?_
  refine h555.jump hc (pc := 0x2b6b) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) 0x31f8 (c + 563) rfl (by omega) fun _ h563 => ?_
  exact Reach.here ⟨rfl, rfl, h563⟩

/-- The transfer entry masks the currency before selecting the native or ERC-20 arm. -/
private theorem take_transferCheck {ctx : CallContext} {s : Frame.State} {W : World}
    {currency recipient amount : U256} {S : List U256} {m : Memory} {G c : Nat}
    {P : Frame.Running → Prop} (hc : ctx.code = code)
    (h : Sh W s (currency :: recipient :: amount :: S) m G c)
    (canonicalCurrency : U256.and currency mask160 = currency)
    (gas : c + 28 ≤ G) (room : S.length + 7 < 1024)
    (k : ∀ t, Sh W t (0x32ea :: currency :: currency :: currency :: amount :: recipient :: S)
      m G (c + 28) → Reach ⟨0x3218, ctx, t⟩ P) :
    Reach ⟨0x31f8, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x31f8) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 1) (by omega) fun _ h1 => ?_
  refine h1.swap hc (pc := 0x31f9) 0 (S' := recipient :: currency :: amount :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 4) (by omega) fun _ h4 => ?_
  refine h4.swap hc (pc := 0x31fa) 1 (S' := amount :: currency :: recipient :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 7) (by omega) fun _ h7 => ?_
  refine h7.swap hc (pc := 0x31fb) 0 (S' := currency :: amount :: recipient :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 10) (by omega) fun _ h10 => ?_
  refine h10.push hc (pc := 0x31fc) (List.replicate 20 0xff)
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    mask160 (c + 13) (by decide +kernel) (by omega) fun _ h13 => ?_
  refine h13.dup hc (pc := 0x3211) 1 (v := currency) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 16) (by omega) fun _ h16 => ?_
  refine h16.bin hc (pc := 0x3212) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) currency canonicalCurrency (c + 19) (by omega) fun _ h19 => ?_
  refine h19.swap hc (pc := 0x3213) 0 (S' := currency :: currency :: amount :: recipient :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 22) (by omega) fun _ h22 => ?_
  refine h22.dup hc (pc := 0x3214) 1 (v := currency) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 25) (by omega) fun _ h25 => ?_
  refine h25.push hc (pc := 0x3215) [0x32, 0xea]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x32ea (c + 28) rfl (by omega) fun _ h28 => ?_
  exact k _ h28

/-- The native transfer arm reaches its value CALL with zero-length
input and output windows and the remaining gas as the requested gas. -/
theorem take_nativeTransferReady {ctx : CallContext} {s : Frame.State} {W : World}
    {recipient amount : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (0 :: recipient :: amount :: S) m G c)
    (gas : c + 61 ≤ G) (room : S.length + 9 < 1024) :
    Reach ⟨0x31f8, ctx, s⟩ fun r => r.pc = 0x3222 ∧ r.context = ctx ∧
      Sh W r.state ((G - (c + 61)).toU256 :: recipient :: amount :: 0 :: 0 :: 0 :: 0 ::
        recipient :: S) m G (c + 61) := by
  have push0 := (forks_opcodes _ fork).1
  refine take_transferCheck hc h (by decide +kernel) (by omega) (by omega) fun _ h => ?_
  refine h.jumpi_fall hc (pc := 0x3218) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 38) (by omega) fun _ h38 => ?_
  refine h38.pop hc (pc := 0x3219) (nextAt_trie (by decide +kernel)) (by omega) (c + 40) (by omega) fun _ h40 => ?_
  refine h40.pop hc (pc := 0x321a) (nextAt_trie (by decide +kernel)) (by omega) (c + 42) (by omega) fun _ h42 => ?_
  refine h42.push0 hc (pc := 0x321b) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 44) (by omega) fun _ h44 => ?_
  refine h44.dup hc (pc := 0x321c) 0 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 47) (by omega) fun _ h47 => ?_
  refine h47.dup hc (pc := 0x321d) 0 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 50) (by omega) fun _ h50 => ?_
  refine h50.dup hc (pc := 0x321e) 0 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 53) (by omega) fun _ h53 => ?_
  refine h53.swap hc (pc := 0x321f) 3 (S' := amount :: 0 :: 0 :: 0 :: 0 :: recipient :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 56) (by omega) fun _ h56 => ?_
  refine h56.dup hc (pc := 0x3220) 5 (v := recipient) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 59) (by omega) fun _ h59 => ?_
  refine h59.gasop hc (pc := 0x3221) (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 61) (by omega) fun _ h61 => ?_
  exact Reach.here ⟨rfl, rfl, h61⟩

private def takeTransferSelector : U256 :=
  0xa9059cbb00000000000000000000000000000000000000000000000000000000

/-- The two-word payload supplied to the ERC-20 transfer child. -/
def takeTransferPacket (recipient amount : U256) : Bytes :=
  [0xa9, 0x05, 0x9c, 0xbb] ++ recipient.toBytes ++ amount.toBytes

/-- The ERC-20 arm writes the transfer payload and opens a 32-byte
output window at zero. The three writes pay the memory expansion. -/
theorem take_erc20TransferReady {ctx : CallContext} {s : Frame.State} {W : World}
    {currency recipient amount : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency :: recipient :: amount :: S) m G c)
    (nonzero : currency ≠ 0) (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (size : m.size = 96) (pointer : m.wordAt 0x40 = 0xa0)
    (gas : c + 139 ≤ G) (room : S.length + 15 < 1024) :
    Reach ⟨0x31f8, ctx, s⟩ fun r => r.pc = 0x3341 ∧ r.context = ctx ∧
      ∃ encoded, encoded.size = 256 ∧ Array.sliceD encoded.data 0xa0 68 0 = takeTransferPacket recipient amount ∧
        Sh W r.state ((G - (c + 139)).toU256 :: currency :: 0 :: 0xa0 :: 0x44 :: 0 :: 0x20 ::
          0x40 :: 0 :: 0xa0 :: currency :: S) encoded G (c + 139) := by
  have push0 := (forks_opcodes _ fork).1
  let header := m.write 0xa0 takeTransferSelector.toBytes
  let withRecipient := header.write 0xa4 recipient.toBytes
  let encoded := withRecipient.write 0xc4 amount.toBytes
  have headerSize : header.size = 192 :=
    (size_mstore size (by decide) 0xa0 takeTransferSelector).trans (by decide)
  have recipientSize : withRecipient.size = 224 :=
    (size_mstore headerSize (by decide) 0xa4 recipient).trans (by decide)
  have encodedSize : encoded.size = 256 :=
    (size_mstore recipientSize (by decide) 0xc4 amount).trans (by decide)
  have pointerIn : memorySizeAfterAccess m.size 0x40 32 = m.size := by rw [size]; decide
  have storeHead : Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses m.size [(0xa0, 32)]) -
      calculateMemoryGasCost m.size) = 12 := by rw [size]; decide
  have storeRecipient : Gas.veryLow + (
      calculateMemoryGasCost (memorySizeAfterAccesses header.size [(0xa4, 32)]) -
        calculateMemoryGasCost header.size) = 6 := by rw [headerSize]; decide
  have storeAmount : Gas.veryLow + (
      calculateMemoryGasCost (memorySizeAfterAccesses withRecipient.size [(0xc4, 32)]) -
        calculateMemoryGasCost withRecipient.size) = 6 := by rw [recipientSize]; decide
  have selectorBytes : (encoded.read 0xa0 4).1 = [0xa9, 0x05, 0x9c, 0xbb] := by
    change ((withRecipient.write 0xc4 amount.toBytes).read 0xa0 4).1 = _
    rw [read_write_ne withRecipient 0xa0 4 0xc4 _ (Or.inr (by decide))]
    change ((header.write 0xa4 recipient.toBytes).read 0xa0 4).1 = _
    rw [read_write_ne header 0xa0 4 0xa4 _ (Or.inr (by decide))]
    exact (read_prefix_of_wordAt header 0xa0 4 takeTransferSelector (by decide)
      (wordAt_mstore m 0xa0 takeTransferSelector)).trans (by decide +kernel)
  have recipientBytes : (encoded.read 0xa4 32).1 = recipient.toBytes := by
    change ((withRecipient.write 0xc4 amount.toBytes).read 0xa4 32).1 = _
    rw [read_write_ne withRecipient 0xa4 32 0xc4 _ (Or.inr (by decide))]
    rw [Memory.read_wordAt_bytes, show withRecipient.wordAt 0xa4 = recipient from
      wordAt_mstore header 0xa4 recipient]
  have amountBytes : (encoded.read 0xc4 32).1 = amount.toBytes := by
    rw [Memory.read_wordAt_bytes, show encoded.wordAt 0xc4 = amount from
      wordAt_mstore withRecipient 0xc4 amount]
  have payload : Array.sliceD encoded.data 0xa0 68 0 = takeTransferPacket recipient amount := by
    rw [← read_fst, Memory.read_append encoded 0xa0 36 32,
      Memory.read_append encoded 0xa0 4 32, selectorBytes, recipientBytes, amountBytes, takeTransferPacket]
  refine take_transferCheck hc h canonicalCurrency (by omega) (by omega) fun _ h => ?_
  refine h.jumpi_taken hc (pc := 0x3218) (jumpAt_trie (by decide +kernel)) nonzero
    (by decide +kernel) (by omega) 0x32ea (c + 38) rfl (by omega) fun _ h38 => ?_
  refine h38.jumpdest hc (pc := 0x32ea) (jumpAt_trie (by decide +kernel)) (by omega)
    (c + 39) (by omega) fun _ h39 => ?_
  refine h39.push hc (pc := 0x32eb) [0x20]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x20 (c + 42) rfl (by omega) fun _ h42 => ?_
  refine h42.push0 hc (pc := 0x32ed) (by decide) (nextAt_trie (by decide +kernel)) push0
    (by omega) (by simp only [List.length_cons]; omega) (c + 44) (by omega) fun _ h44 => ?_
  refine h44.push hc (pc := 0x32ee) [0x44]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x44 (c + 47) rfl (by omega) fun _ h47 => ?_
  refine h47.dup hc (pc := 0x32f0) 1 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 50) (by omega) fun _ h50 => ?_
  refine h50.swap hc (pc := 0x32f1) 4 (S' := currency :: 0x44 :: 0 :: 0x20 :: currency :: 0 :: amount :: recipient :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 53) (by omega) fun _ h53 => ?_
  refine h53.swap hc (pc := 0x32f2) 6 (S' := recipient :: 0x44 :: 0 :: 0x20 :: currency :: 0 :: amount :: currency :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 56) (by omega) fun _ h56 => ?_
  refine h56.dup hc (pc := 0x32f3) 2 (v := 0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 59) (by omega) fun _ h59 => ?_
  refine h59.push hc (pc := 0x32f4) [0x40]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x40 (c + 62) rfl (by omega) fun _ h62 => ?_
  refine h62.swap hc (pc := 0x32f6) 5 (S' := currency :: 0 :: recipient :: 0x44 :: 0 :: 0x20 :: 0x40 :: 0 :: amount :: currency :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 65) (by omega) fun _ h65 => ?_
  refine h65.push hc (pc := 0x32f7) (List.replicate 20 0xff)
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    mask160 (c + 68) (by decide +kernel) (by omega) fun _ h68 => ?_
  refine h68.swap hc (pc := 0x330c) 8 (S' := amount :: currency :: 0 :: recipient :: 0x44 :: 0 :: 0x20 :: 0x40 :: 0 :: mask160 :: currency :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 71) (by omega) fun _ h71 => ?_
  refine h71.dup hc (pc := 0x330d) 7 (v := 0x40) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 74) (by omega) fun _ h74 => ?_
  refine h74.mload hc (pc := 0x330e) (nextAt_trie (by decide +kernel)) pointerIn
    (by omega) (by simp only [List.length_cons]; omega) 0xa0 pointer (c + 77) (by omega) fun _ h77 => ?_
  refine h77.swap hc (pc := 0x330f) 9 (S' := mask160 :: amount :: currency :: 0 :: recipient :: 0x44 :: 0 :: 0x20 :: 0x40 :: 0 :: 0xa0 :: currency :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 80) (by omega) fun _ h80 => ?_
  refine h80.dup hc (pc := 0x3310) 10 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 83) (by omega) fun _ h83 => ?_
  refine h83.swap hc (pc := 0x3311) 4 (S' := recipient :: mask160 :: amount :: currency :: 0 :: 0xa0 :: 0x44 :: 0 :: 0x20 :: 0x40 :: 0 :: 0xa0 :: currency :: S) rfl
    (nextAt_trie (by decide +kernel)) (by omega) (c + 86) (by omega) fun _ h86 => ?_
  refine h86.push hc (pc := 0x3312) [0xa9, 0x05, 0x9c, 0xbb, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
      0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    takeTransferSelector (c + 89) (by decide +kernel) (by omega) fun _ h89 => ?_
  refine h89.dup hc (pc := 0x3333) 6 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 92) (by omega) fun _ h92 => ?_
  refine h92.mstore hc (pc := 0x3334) (nextAt_trie (by decide +kernel)) (k := 12) storeHead
    (by omega) (c + 104) (by omega) fun _ h104 => ?_
  refine h104.bin hc (pc := 0x3335) (op := .and) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) recipient canonicalRecipient (c + 107) (by omega) fun _ h107 => ?_
  refine h107.push hc (pc := 0x3336) [0x04]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    4 (c + 110) rfl (by omega) fun _ h110 => ?_
  refine h110.dup hc (pc := 0x3338) 5 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 113) (by omega) fun _ h113 => ?_
  refine h113.bin hc (pc := 0x3339) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xa4 (by decide +kernel) (c + 116) (by omega) fun _ h116 => ?_
  refine h116.mstore hc (pc := 0x333a) (nextAt_trie (by decide +kernel)) (k := 6) storeRecipient
    (by omega) (c + 122) (by omega) fun _ h122 => ?_
  refine h122.push hc (pc := 0x333b) [0x24]
    (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
    0x24 (c + 125) rfl (by omega) fun _ h125 => ?_
  refine h125.dup hc (pc := 0x333d) 4 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 128) (by omega) fun _ h128 => ?_
  refine h128.bin hc (pc := 0x333e) (op := .add) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) 0xc4 (by decide +kernel) (c + 131) (by omega) fun _ h131 => ?_
  refine h131.mstore hc (pc := 0x333f) (nextAt_trie (by decide +kernel)) (k := 6) storeAmount
    (by omega) (c + 137) (by omega) fun _ h137 => ?_
  refine h137.gasop hc (pc := 0x3340) (nextAt_trie (by decide +kernel))
    (by omega) (by simp only [List.length_cons]; omega) (c + 139) (by omega) fun _ h139 => ?_
  exact Reach.here ⟨rfl, rfl, encoded, encodedSize, payload, h139⟩

/-- Open the ERC-20 transfer and record its pre-CALL world. -/
private theorem take_erc20TransferCallWithWorld {ctx : CallContext} {s : Frame.State} {W : World}
    {currency recipient amount : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency :: recipient :: amount :: S) m G c)
    (nonzero : currency ≠ 0) (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (size : m.size = 96) (pointer : m.wordAt 0x40 = 0xa0)
    (depth : ctx.depthLeft ≠ 0)
    (ordinary : getDelegatedCodeAddress (W.state.get currency.toAddress).code = none)
    (gas : c + 2739 ≤ G) (width : G < 2 ^ 256) (room : S.length + 15 < 1024) :
    Reach ⟨0x31f8, ctx, s⟩ fun r => r.pc = 0x3341 ∧ r.context = ctx ∧ r.state.world = W ∧
      r.state.machine.gasLeft = G - (c + 139) ∧ r.state.machine.memory.size = 256 ∧
      ∃ access, access ≤ 2600 ∧
        step r = .ok (.spawn
          ⟨callMessage ctx (except64th (G - (c + 139) - access)) 0 ctx.recipient currency.toAddress
              currency.toAddress true false (takeTransferPacket recipient amount)
              (W.state.get currency.toAddress).code false,
            callCheckpoint r.state currency.toAddress (0x40 :: 0 :: 0xa0 :: currency :: S)
              (except64th (G - (c + 139) - access) + access) [(0xa0, 68), (0, 32)]⟩
          ⟨.call 0 32, false⟩ 0x3342) := by
  refine (take_erc20TransferReady hc fork h nonzero canonicalCurrency canonicalRecipient
    size pointer (by omega) room).mono ?_
  rintro ⟨pc, context, state⟩ ⟨atCall, sameContext, encoded, encodedSize, payload, ready⟩
  change pc = 0x3341 at atCall
  change context = ctx at sameContext
  subst pc
  subst context
  have inside : calculateMemoryGasCost (memorySizeAfterAccesses encoded.size
      [((0xa0 : U256).toNat, (0x44 : U256).toNat), ((0 : U256).toNat, (0x20 : U256).toNat)]) -
      calculateMemoryGasCost encoded.size = 0 := by
    rw [encodedSize]
    decide
  obtain ⟨access, bounded, spawned⟩ := ready.call_step (pc := 0x3341) hc (nextAt_trie (by decide +kernel))
    fork ordinary depth inside (by omega) width
  change Array.sliceD encoded.data (0xa0 : U256).toNat (0x44 : U256).toNat 0 =
    takeTransferPacket recipient amount at payload
  rw [payload] at spawned
  exact ⟨rfl, rfl, ready.world, ready.gas, (by rw [ready.memory, encodedSize]), access, bounded, spawned⟩

/-- The deployed ERC-20 transfer CALL sends the checked packet, with
zero value and the EIP-150 gas grant. -/
theorem take_erc20TransferCall {ctx : CallContext} {s : Frame.State} {W : World}
    {currency recipient amount : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency :: recipient :: amount :: S) m G c)
    (nonzero : currency ≠ 0) (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (size : m.size = 96) (pointer : m.wordAt 0x40 = 0xa0)
    (depth : ctx.depthLeft ≠ 0)
    (ordinary : getDelegatedCodeAddress (W.state.get currency.toAddress).code = none)
    (gas : c + 2739 ≤ G) (width : G < 2 ^ 256) (room : S.length + 15 < 1024) :
    Reach ⟨0x31f8, ctx, s⟩ fun r => r.pc = 0x3341 ∧ r.context = ctx ∧
      r.state.machine.gasLeft = G - (c + 139) ∧ r.state.machine.memory.size = 256 ∧
      ∃ access, access ≤ 2600 ∧
        step r = .ok (.spawn
          ⟨callMessage ctx (except64th (G - (c + 139) - access)) 0 ctx.recipient currency.toAddress
              currency.toAddress true false (takeTransferPacket recipient amount)
              (W.state.get currency.toAddress).code false,
            callCheckpoint r.state currency.toAddress (0x40 :: 0 :: 0xa0 :: currency :: S)
              (except64th (G - (c + 139) - access) + access) [(0xa0, 68), (0, 32)]⟩
          ⟨.call 0 32, false⟩ 0x3342) := by
  refine (take_erc20TransferCallWithWorld hc fork h nonzero canonicalCurrency canonicalRecipient
    size pointer depth ordinary gas width room).mono ?_
  rintro r ⟨atCall, sameContext, _, left, paid, access, bounded, spawned⟩
  exact ⟨atCall, sameContext, left, paid, access, bounded, spawned⟩

/-- **The native CALL's code access** (EIP-7702): with the callee warmed, the fork's resolution
of a delegation designator in the callee's code. Its five parts are whether precompiles are
disabled, the address whose code runs, that code, the charge for the delegate's access, and the
state with the delegate warmed. With no designator (or delegation off) it is the callee's own code
at no charge. -/
def takeNativeAccess (ctx : CallContext) (s : Frame.State) (callee : Address) :
    Bool × Address × ByteArray × Nat × Frame.State :=
  ForkRules.accessDelegation ctx.block.rules (s.addAccessedAddress callee) callee

/-- The native CALL's access (the callee's, then a delegate's), possible account creation, and
value transfer charge. -/
def takeNativeTariff (ctx : CallContext) (s : Frame.State) (callee : Address) : Nat :=
  ctx.block.rules.gas.accessCost callee s.accessedAddresses + (takeNativeAccess ctx s callee).2.2.2.1 +
    (if ¬ (s.account callee).isEmpty then 0 else Gas.newAccount) + ctx.block.rules.gas.callValue

/-- The native CALL's checkpoint: `callCheckpoint`, with the callee and any delegate warmed. -/
def takeNativeCheckpoint (ctx : CallContext) (s : Frame.State) (callee : Address)
    (rest : List U256) (cost : Nat) : Frame.State :=
  { callCheckpoint s callee rest cost [(0, 0), (0, 0)] with
    substate := (takeNativeAccess ctx s callee).2.2.2.2.substate }

/-- The child message of the native CALL: the transfer to `callee` of `amount`, with gas
`childGas`, running the code the access resolves to. -/
def takeNativeMessage (ctx : CallContext) (s : Frame.State) (callee : Address) (childGas : Nat)
    (amount : U256) : Message :=
  callMessage ctx childGas amount ctx.recipient callee (takeNativeAccess ctx s callee).2.1 true false []
    (takeNativeAccess ctx s callee).2.2.1 (takeNativeAccess ctx s callee).1

/-- With delegation on and a designator naming `d` in the callee's code, the nested code access
runs `d`'s code, charging `d`'s access and warming it. -/
theorem accessDelegation_of_some (rules : ForkRules) (s : Frame.State) (a d : Address)
    (on : rules.delegationEnabled = true) (h : getDelegatedCodeAddress (s.code a) = some d) :
    ForkRules.accessDelegation rules s a =
      ⟨true, d, s.code d, rules.gas.accessCost d s.accessedAddresses, s.addAccessedAddress d⟩ := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  simp only [on, ↓reduceIte, h]

/-- With delegation off, the nested code access is the callee's own code at no charge. -/
theorem accessDelegation_of_off (rules : ForkRules) (s : Frame.State) (a : Address)
    (off : rules.delegationEnabled = false) :
    ForkRules.accessDelegation rules s a = ⟨false, a, s.code a, 0, s⟩ := by
  unfold ForkRules.accessDelegation
  simp only [off, Bool.false_eq_true, ↓reduceIte]

/-- Under the walks' rules the delegate's charge and the account-creation charge of a native
CALL together cost at most `Gas.newAccount`: a delegated callee holds code, so it is not new. -/
theorem takeNativeAccess_charge_le {ctx : CallContext} (fork : WalkRules ctx.block.fork)
    (s : Frame.State) (callee : Address) :
    (takeNativeAccess ctx s callee).2.2.2.1 +
      (if ¬ (s.account callee).isEmpty then 0 else Gas.newAccount) ≤ 25000 := by
  have schedule : ctx.block.rules.gas = pragueGasSchedule := (forks_gas _ fork).1
  unfold takeNativeAccess
  cases on : ctx.block.rules.delegationEnabled with
  | false =>
    rw [accessDelegation_of_off _ _ _ on]
    change 0 + _ ≤ 25000
    have fee : Gas.newAccount = 25000 := rfl
    split <;> omega
  | true =>
    cases h : getDelegatedCodeAddress ((s.addAccessedAddress callee).code callee) with
    | none =>
      rw [accessDelegation_of_none _ _ _ h]
      change 0 + _ ≤ 25000
      have fee : Gas.newAccount = 25000 := rfl
      split <;> omega
    | some d =>
      rw [accessDelegation_of_some _ _ _ _ on h, schedule]
      have cold := accessCost_le_cold d (s.addAccessedAddress callee).accessedAddresses
      have held : ¬ (s.account callee).isEmpty := by
        intro empty
        have sized : ((s.addAccessedAddress callee).code callee).size = 23 := by
          unfold getDelegatedCodeAddress at h
          split at h
          · rename_i valid
            exact valid.1
          · cases h
        exact absurd (empty.1.symm.trans sized) (by decide)
      simp only [held, not_false_eq_true, ↓reduceIte]
      change pragueGasSchedule.accessCost d _ + 0 ≤ 25000
      omega

private theorem take_nativeCallStep {ctx : CallContext} {s : Frame.State}
    {requested recipient amount : U256} {S : List U256} {cost childGas : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (notStatic : ctx.isStatic = false)
    (stack : s.machine.stack = requested :: recipient :: amount :: 0 :: 0 :: 0 :: 0 :: S)
    (depth : ctx.depthLeft ≠ 0) (nonzero : amount ≠ 0)
    (funds : ¬ (s.account ctx.recipient).balance < amount)
    (pay : cost ≤ s.machine.gasLeft)
    (quote : MessageCall.gasCostAndChildGas amount.toNat requested.toNat s.machine.gasLeft
      0 (takeNativeTariff ctx s recipient.toAddress) = (cost, childGas)) :
    step ⟨0x3222, ctx, s⟩ = .ok (.spawn
      ⟨takeNativeMessage ctx s recipient.toAddress childGas amount,
        takeNativeCheckpoint ctx s recipient.toAddress S cost⟩
      ⟨.call 0 0, false⟩ 0x3223) := by
  have decoded : NextOp.At ctx.code 0x3222 (.message .call) :=
    dec_next hc (nextAt_trie (by decide +kernel))
  have hsg : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have hacc : ctx.block.rules.access = .eip2929 := (forks_access _ fork).2
  obtain ⟨⟨stk, mem, gl, sg, rd⟩, w, sub, tr⟩ := s
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.accessedAddresses, takeNativeTariff, takeNativeMessage, takeNativeCheckpoint,
    takeNativeAccess] at stack funds pay quote ⊢
  subst stk
  have extension (machine : Machine) : machine.memoryExpansionCost [(0, 0), (0, 0)] = 0 := by
    change calculateMemoryGasCost machine.memory.size - calculateMemoryGasCost machine.memory.size = 0
    exact Nat.sub_self _
  have resolve : ∃ dis ca cd dc sub', ∀ machine : Machine, ForkRules.accessDelegation ctx.block.rules
      (Frame.State.addAccessedAddress ⟨machine, w, sub, tr⟩ recipient.toAddress) recipient.toAddress =
        ⟨dis, ca, cd, dc, ⟨machine, w, sub', tr⟩⟩ := by
    cases on : ctx.block.rules.delegationEnabled with
    | false =>
      exact ⟨false, recipient.toAddress, (w.state.get recipient.toAddress).code, 0,
        sub.addAccessedAddress recipient.toAddress, fun machine => accessDelegation_of_off _ _ _ on⟩
    | true =>
      cases h : getDelegatedCodeAddress (w.state.get recipient.toAddress).code with
      | none =>
        exact ⟨false, recipient.toAddress, (w.state.get recipient.toAddress).code, 0,
          sub.addAccessedAddress recipient.toAddress, fun machine => accessDelegation_of_none _ _ _ h⟩
      | some d =>
        exact ⟨true, d, (w.state.get d).code,
          ctx.block.rules.gas.accessCost d (sub.addAccessedAddress recipient.toAddress).accessedAddresses,
          (sub.addAccessedAddress recipient.toAddress).addAccessedAddress d,
          fun machine => accessDelegation_of_some _ _ _ _ on h⟩
  obtain ⟨dis, ca, cd, dc, sub', resolved⟩ := resolve
  simp only [resolved] at quote ⊢
  rw [step_of_next decoded]
  simp only [NextOp.step, MessageOp.step, hsg, hacc, MessageOp.Outcome.ofExcept,
    MessageOp.Outcome.toStep, NextOp.size, Frame.State.pop, Frame.State.popToAddress,
    Frame.State.popToNat, Frame.State.liftMachineValue, Machine.pop, Machine.popToAddress,
    Machine.popToNat, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, resolved]
  simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
    Frame.State.account, Frame.State.state,
    extension, U256.toNat_zero, nonzero, or_false, ↓reduceIte, Nat.add_zero, Frame.State.chargeGas,
    Frame.State.liftMachine, Machine.chargeGas, safeSub, quote, pay, Frame.State.withMachine,
    Except.assert, funds, notStatic, Bool.not_false, prepareCall.step, depth]
  rfl

/-- **Under the walks' rules a native CALL's tariff is at most `36600`**: `2600` for a cold callee,
`25000` for a new account (a delegated callee holds code, so is not new; its delegate's access is at
most `2600`), and `9000` for the value. -/
theorem takeNativeTariff_le {ctx : CallContext} (fork : WalkRules ctx.block.fork) (s : Frame.State)
    (callee : Address) : takeNativeTariff ctx s callee ≤ 36600 := by
  have schedule : ctx.block.rules.gas = pragueGasSchedule := (forks_gas _ fork).1
  have access : pragueGasSchedule.accessCost callee s.accessedAddresses ≤ 2600 :=
    accessCost_le_cold _ _
  have charge := takeNativeAccess_charge_le fork s callee
  unfold takeNativeTariff
  rw [schedule]
  change pragueGasSchedule.accessCost callee s.accessedAddresses +
    (takeNativeAccess ctx s callee).2.2.2.1 +
    (if ¬ (s.account callee).isEmpty then 0 else Gas.newAccount) + 9000 ≤ 36600
  omega

/-- **The take's native send is charged at most `T`**: at every point of the take frame `f`'s run
that reaches the native `CALL` (`0x3222`) on the world `posted`, the `CALL`'s tariff for `recipient`
(`takeNativeTariff`: access, delegate, account creation, value) is at most `T`. Vacuous at `T` of
`36600` or more, which the walk bounds by itself (`takeNativeTariff_le`). -/
def TakeTariffWithin (f : Frame) (recipient : Address) (posted : World) (T : Nat) : Prop :=
  T < 36600 → ∀ running site, enter f = .run running → Nonempty (Frame.Run.Prefix running site) →
    site.pc = 0x3222 → site.state.world = posted →
    takeNativeTariff f.message.context site.state recipient ≤ T

/-- The worst tariff, `36600`, needs nothing. -/
theorem TakeTariffWithin.worst (f : Frame) (recipient : Address) (posted : World) :
    TakeTariffWithin f recipient posted 36600 := fun lt => absurd lt (Nat.lt_irrefl _)

/-- Open the native transfer and record its pre-CALL world, with its tariff bounded by `T` at the
`CALL` (`tariffAt`) and gas for that tariff. -/
private theorem take_nativeTransferCallWithWorldAt {ctx : CallContext} {s : Frame.State} {W : World}
    {recipient amount : U256} {S : List U256} {m : Memory} {G c T : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (0 :: recipient :: amount :: S) m G c)
    (notStatic : ctx.isStatic = false) (nonzero : amount ≠ 0)
    (depth : ctx.depthLeft ≠ 0) (funds : ¬ (W.state.get ctx.recipient).balance < amount)
    (tariffAt : ∀ r : Frame.Running, Nonempty (Frame.Run.Prefix ⟨0x31f8, ctx, s⟩ r) →
      r.pc = 0x3222 → r.state.world = W → takeNativeTariff ctx r.state recipient.toAddress ≤ T)
    (gas : c + 61 + T ≤ G) (width : G < 2 ^ 256) (room : S.length + 9 < 1024) :
    Reach ⟨0x31f8, ctx, s⟩ fun r => r.pc = 0x3222 ∧ r.context = ctx ∧ r.state.world = W ∧
      r.state.machine.gasLeft = G - (c + 61) ∧
      let tariff := takeNativeTariff ctx r.state recipient.toAddress
      let forwarded := except64th (G - (c + 61) - tariff)
      tariff ≤ T ∧ tariff ≤ 36600 ∧ step r = .ok (.spawn
        ⟨takeNativeMessage ctx r.state recipient.toAddress (forwarded + Gas.callStipend) amount,
          takeNativeCheckpoint ctx r.state recipient.toAddress (recipient :: S) (forwarded + tariff)⟩
        ⟨.call 0 0, false⟩ 0x3223) := by
  obtain ⟨⟨pc, context, state⟩, ⟨pre⟩, atCall, sameContext, ready⟩ :=
    take_nativeTransferReady hc fork h (by omega) room
  change pc = 0x3222 at atCall
  change context = ctx at sameContext
  subst pc
  subst context
  let tariff := takeNativeTariff ctx state recipient.toAddress
  let forwarded := except64th (G - (c + 61) - tariff)
  have tariffBound : tariff ≤ T := tariffAt _ ⟨pre.1⟩ rfl ready.world
  have tariffWorst : tariff ≤ 36600 := takeNativeTariff_le fork state recipient.toAddress
  have pay : tariff + 0 ≤ state.machine.gasLeft := by rw [ready.gas]; omega
  have covered : state.machine.gasLeft ≤ ((G - (c + 61)).toU256).toNat := by
    rw [ready.gas, U256.toNat_toU256_of_lt (by omega)]
  have grant : except64th (state.machine.gasLeft - tariff) ≤ ((G - (c + 61)).toU256).toNat := by
    unfold except64th
    omega
  have positive : amount.toNat ≠ 0 := by
    intro zero
    apply nonzero
    apply U256.toNat_inj
    rw [zero, U256.toNat_zero]
  have quote : MessageCall.gasCostAndChildGas amount.toNat ((G - (c + 61)).toU256).toNat
      state.machine.gasLeft 0 tariff = (forwarded + tariff, forwarded + Gas.callStipend) := by
    simp only [MessageCall.gasCostAndChildGas, positive, Nat.not_lt.mpr pay, ↓reduceIte, Nat.sub_zero]
    have left : state.machine.gasLeft = G - (c + 61) := ready.gas
    rw [Nat.min_eq_right grant, left]
  have priced : forwarded + tariff ≤ state.machine.gasLeft := by
    rw [ready.gas]
    dsimp only [forwarded]
    have cap := except64th_le (G - (c + 61) - tariff)
    omega
  have canPay : ¬ (state.account ctx.recipient).balance < amount := by
    change ¬ (state.world.state.get ctx.recipient).balance < amount
    rw [ready.world]
    exact funds
  have stepEq := take_nativeCallStep hc fork notStatic ready.stack depth nonzero canPay priced quote
  exact ⟨_, ⟨pre⟩, rfl, rfl, ready.world, ready.gas, tariffBound, tariffWorst, stepEq⟩

/-- Open the native transfer and record its pre-CALL world. -/
private theorem take_nativeTransferCallWithWorld {ctx : CallContext} {s : Frame.State} {W : World}
    {recipient amount : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (0 :: recipient :: amount :: S) m G c)
    (notStatic : ctx.isStatic = false) (nonzero : amount ≠ 0)
    (depth : ctx.depthLeft ≠ 0) (funds : ¬ (W.state.get ctx.recipient).balance < amount)
    (gas : c + 61 + 36600 ≤ G) (width : G < 2 ^ 256) (room : S.length + 9 < 1024) :
    Reach ⟨0x31f8, ctx, s⟩ fun r => r.pc = 0x3222 ∧ r.context = ctx ∧ r.state.world = W ∧
      r.state.machine.gasLeft = G - (c + 61) ∧
      let tariff := takeNativeTariff ctx r.state recipient.toAddress
      let forwarded := except64th (G - (c + 61) - tariff)
      tariff ≤ 36600 ∧ step r = .ok (.spawn
        ⟨takeNativeMessage ctx r.state recipient.toAddress (forwarded + Gas.callStipend) amount,
          takeNativeCheckpoint ctx r.state recipient.toAddress (recipient :: S) (forwarded + tariff)⟩
        ⟨.call 0 0, false⟩ 0x3223) :=
  (take_nativeTransferCallWithWorldAt hc fork h notStatic nonzero depth funds
    (fun r _ _ _ => takeNativeTariff_le fork r.state recipient.toAddress) gas width room).mono
    fun _ ⟨atCall, sameContext, world, left, _, bounded, spawned⟩ =>
      ⟨atCall, sameContext, world, left, bounded, spawned⟩

/-- The native arm opens the actual value CALL, with the transfer stipend
and the fork's applicable access and account-creation charges. -/
theorem take_nativeTransferCall {ctx : CallContext} {s : Frame.State} {W : World}
    {recipient amount : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (0 :: recipient :: amount :: S) m G c)
    (notStatic : ctx.isStatic = false) (nonzero : amount ≠ 0)
    (depth : ctx.depthLeft ≠ 0) (funds : ¬ (W.state.get ctx.recipient).balance < amount)
    (gas : c + 61 + 36600 ≤ G) (width : G < 2 ^ 256) (room : S.length + 9 < 1024) :
    Reach ⟨0x31f8, ctx, s⟩ fun r => r.pc = 0x3222 ∧ r.context = ctx ∧
      r.state.machine.gasLeft = G - (c + 61) ∧
      let tariff := takeNativeTariff ctx r.state recipient.toAddress
      let forwarded := except64th (G - (c + 61) - tariff)
      tariff ≤ 36600 ∧ step r = .ok (.spawn
        ⟨takeNativeMessage ctx r.state recipient.toAddress (forwarded + Gas.callStipend) amount,
          takeNativeCheckpoint ctx r.state recipient.toAddress (recipient :: S) (forwarded + tariff)⟩
        ⟨.call 0 0, false⟩ 0x3223) := by
  refine (take_nativeTransferCallWithWorld hc fork h notStatic nonzero depth funds
    gas width room).mono ?_
  rintro r ⟨atCall, sameContext, _, left, bounded, spawned⟩
  exact ⟨atCall, sameContext, left, bounded, spawned⟩

/-- A successful transfer child restores the saved stack and writes up to
the caller's zero-based output capacity. -/
theorem take_resumeSuccessfulTransfer {ctx : CallContext} {child : Frame} {W : World}
    {S : List U256} {capacity returnedGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (fork : WalkRules ctx.block.fork)
    (checkpoint : child.checkpoint.stack = S) (room : S.length < 1024) :
    let result := Frame.Result.success output returnedGas meter W sub trail
    ∃ resumed, resumeCaller ctx.block.rules child ⟨.call 0 capacity, false⟩ (.ok result) = .ok resumed ∧
      Sh W resumed (1 :: S) (child.checkpoint.memory.write 0 (output.take capacity))
        (child.checkpoint.gasLeft + returnedGas) 0 ∧ resumed.machine.returnData = output := by
  let pending : Pending := ⟨.call 0 capacity, false⟩
  let result := Frame.Result.success output returnedGas meter W sub trail
  let saved := child.checkpoint
  let resumed := resumedState ctx.block.rules pending saved result
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : saved.machine.stack.length < 1024 := by
    change saved.stack.length < 1024
    rw [checkpoint]
    exact room
  have settled := resume_success ctx.block.rules pending saved output returnedGas meter W sub trail
    fits (by rw [noStateGas]; intro impossible; cases impossible)
  have actual : resumeCaller ctx.block.rules child pending (.ok result) = .ok resumed := by
    simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint result = _ from settled]
    rfl
  have ready : Sh W resumed (1 :: S) (saved.memory.write 0 (output.take capacity))
      (saved.gasLeft + returnedGas) 0 := by
    dsimp only [resumed, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    refine ⟨?_, rfl, ?_, Nat.zero_le _, rfl⟩
    · change 1 :: saved.stack = 1 :: S
      rw [checkpoint]
    · change saved.gasLeft + returnedGas = saved.gasLeft + returnedGas - 0
      rw [Nat.sub_zero]
  have reply : resumed.machine.returnData = output := by
    dsimp only [resumed, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    rfl
  exact ⟨resumed, actual, ready, reply⟩

private theorem take_stopAfterTransferKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (h : Sh W s S m G c) (gas : c + 1 ≤ G) :
    ∃ out, RunKeeps ⟨0x0e2f, ctx, s⟩ (.ok (.finished [] out)) (CallView.CallsAre · []) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 1) := by
  have enough : Gas.jumpdest ≤ s.machine.gasLeft := by
    rw [h.gas]
    unfold Gas.jumpdest
    omega
  let out := wordPost s s.machine.stack Gas.jumpdest
  have advance : step ⟨0x0e2f, ctx, s⟩ = .ok (.next 0x0e30 out) :=
    Forward.step_jumpdest (r := ⟨0x0e2f, ctx, s⟩)
      (dec_jump hc (pc := 0x0e2f) (jumpAt_trie (by decide +kernel))) enough
  have decoded : HaltOp.At ctx.code 0x0e30 .stop := by
    rw [HaltOp.At, hc, ← getOpT_eq codeTrie]
    rfl
  have finished : step ⟨0x0e30, ctx, out⟩ = .ok (.exit (.finished [] out)) := by
    rw [step_of_halt (r := ⟨0x0e30, ctx, out⟩) decoded]
    rfl
  refine ⟨out, RunKeeps.callFree (.next advance (.halt finished)) trivial, h.world, ?_⟩
  change s.machine.gasLeft - 1 = _
  rw [h.gas, Nat.sub_sub]

private theorem take_stopAfterTransfer {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (h : Sh W s S m G c) (gas : c + 1 ≤ G) :
    ∃ out, Nonempty (Frame.Run ⟨0x0e2f, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 1) :=
  let ⟨out, keeps, world, left⟩ := take_stopAfterTransferKeeps hc h gas
  ⟨out, keeps.nonempty, world, left⟩

/-- `take_nativeTransferReply`, keeping that the take makes no further call. -/
theorem take_nativeTransferReplyKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {recipient : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (h : Sh W s (1 :: recipient :: 0x0e2f :: S) m G c)
    (gas : c + 27 ≤ G) (room : S.length + 4 < 1024) :
    ∃ out, RunKeeps ⟨0x3223, ctx, s⟩ (.ok (.finished [] out)) (CallView.CallsAre · []) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 27) := by
  have reachesStop : Reach ⟨0x3223, ctx, s⟩ fun r => r.pc = 0x0e2f ∧ r.context = ctx ∧
      Sh W r.state S m G (c + 26) := by
    refine h.un hc (pc := 0x3223) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega)
      0 (by decide +kernel) (c + 3) (by omega) fun _ h3 => ?_
    refine h3.push hc (pc := 0x3224) [0x32, 0x2a] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x322a (c + 6) rfl (by omega) fun _ h6 => ?_
    refine h6.jumpi_fall hc (pc := 0x3227) (jumpAt_trie (by decide +kernel))
      (by omega) (c + 16) (by omega) fun _ h16 => ?_
    refine h16.pop hc (pc := 0x3228) (nextAt_trie (by decide +kernel))
      (by omega) (c + 18) (by omega) fun _ h18 => ?_
    exact h18.jump hc (pc := 0x3229) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x0e2f (c + 26) rfl (by omega) fun _ ready => Reach.here ⟨rfl, rfl, ready⟩
  obtain ⟨⟨pc, actual, state⟩, ⟨path⟩, atStop, sameContext, ready⟩ := reachesStop
  change pc = 0x0e2f at atStop
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨out, tail, world, left⟩ := take_stopAfterTransferKeeps hc ready (by omega)
  exact ⟨out, RunKeeps.prefix path tail, world, left⟩

/-- A successful native child hands control back to the take, which stops
with empty output after 27 caller gas. -/
theorem take_nativeTransferReply {ctx : CallContext} {s : Frame.State} {W : World}
    {recipient : U256} {S : List U256} {m : Memory} {G c : Nat}
    (hc : ctx.code = code) (h : Sh W s (1 :: recipient :: 0x0e2f :: S) m G c)
    (gas : c + 27 ≤ G) (room : S.length + 4 < 1024) :
    ∃ out, Nonempty (Frame.Run ⟨0x3223, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 27) :=
  let ⟨out, keeps, world, left⟩ := take_nativeTransferReplyKeeps hc h gas room
  ⟨out, keeps.nonempty, world, left⟩

private theorem take_erc20ReplyFlags {ctx : CallContext} {s : Frame.State} {W : World}
    {currency : U256} {S : List U256} {m : Memory} {G c : Nat} {output : Bytes}
    {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s (1 :: 0x40 :: 0 :: 0xa0 :: currency :: 0x0e2f :: S) m G c)
    (reply : s.machine.returnData = output) (gas : c + 13 ≤ G) (room : S.length + 10 < 1024)
    (k : ∀ t, Sh W t (U256.gtCheck output.length.toU256 0x1f :: U256.eqCheck output.length.toU256 0 ::
      1 :: 0x40 :: 0 :: 0xa0 :: currency :: 0x0e2f :: S) m G (c + 13) →
      Reach ⟨0x3348, ctx, t⟩ P) :
    Reach ⟨0x3342, ctx, s⟩ P := by
  let rest : List U256 := 1 :: 0x40 :: 0 :: 0xa0 :: currency :: 0x0e2f :: S
  let len := output.length.toU256
  let flag := U256.eqCheck len 0
  let s2 := wordPost s (len :: rest) 2
  let s5 := wordPost s2 (flag :: rest) 3
  let s8 := wordPost s5 (0x1f :: flag :: rest) 3
  let s10 := wordPost s8 (len :: 0x1f :: flag :: rest) 2
  have d2 : step ⟨0x3342, ctx, s⟩ = .ok (.next 0x3343 s2) := by
    have advance := Forward.step_context (r := ⟨0x3342, ctx, s⟩) (op := .returndatasize) rfl
      (dec_plain hc (nextAt_trie (pc := 0x3342) (by decide +kernel)))
      (by change 2 ≤ s.machine.gasLeft; rw [h.gas]; omega)
      (by rw [h.stack]; simp only [List.length_cons]; omega)
    dsimp only at advance
    rw [reply, h.stack] at advance
    exact advance
  have d5 : step ⟨0x3343, ctx, s2⟩ = .ok (.next 0x3344 s5) :=
    Forward.step_unary (r := ⟨0x3343, ctx, s2⟩) (op := .iszero) rfl
      (dec_plain hc (nextAt_trie (pc := 0x3343) (by decide +kernel))) rfl
      (by change 3 ≤ s.machine.gasLeft - 2; rw [h.gas]; omega)
      (by dsimp only [rest]; simp only [List.length_cons]; omega)
  have d8 : step ⟨0x3344, ctx, s5⟩ = .ok (.next 0x3346 s8) := by
    have advance := Forward.step_push (r := ⟨0x3344, ctx, s5⟩)
      (dec_push hc (bs := [0x1f]) (hb := by decide) (nextAt_trie (pc := 0x3344) (by decide +kernel))) (by decide)
      (by change 3 ≤ s.machine.gasLeft - 2 - 3; rw [h.gas]; omega)
      (by change (flag :: rest).length < 1024; dsimp only [rest]; simp only [List.length_cons]; omega)
    exact advance
  have d10 : step ⟨0x3346, ctx, s8⟩ = .ok (.next 0x3347 s10) := by
    have advance := Forward.step_context (r := ⟨0x3346, ctx, s8⟩) (op := .returndatasize) rfl
      (dec_plain hc (nextAt_trie (pc := 0x3346) (by decide +kernel)))
      (by change 2 ≤ s.machine.gasLeft - 2 - 3 - 3; rw [h.gas]; omega)
      (by change (0x1f :: flag :: rest).length < 1024
          dsimp only [rest]
          simp only [List.length_cons]
          omega)
    change step ⟨0x3346, ctx, s8⟩ =
      .ok (.next 0x3347 (wordPost s8 (s.machine.returnData.length.toU256 :: 0x1f :: flag :: rest) 2)) at advance
    rw [reply] at advance
    exact advance
  refine Reach.next d2 (Reach.next d5 (Reach.next d8 (Reach.next d10 ?_)))
  have h10 : Sh W s10 (len :: 0x1f :: flag :: rest) m G (c + 10) := by
    refine ⟨rfl, h.memory, ?_, by omega, h.world⟩
    change s.machine.gasLeft - 2 - 3 - 3 - 2 = G - (c + 10)
    rw [h.gas]
    omega
  exact h10.bin hc (pc := 0x3347) (op := .gt) rfl (nextAt_trie (by decide +kernel))
    (by omega) (by dsimp only [rest]; simp only [List.length_cons]; omega)
    (U256.gtCheck len 0x1f) rfl (c + 13) (by omega) k

/-- `take_erc20TransferReply`, keeping that the take makes no further call. -/
theorem take_erc20TransferReplyKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {currency : U256} {S : List U256} {m : Memory} {G c : Nat} {output : Bytes}
    (hc : ctx.code = code) (h : Sh W s (1 :: 0x40 :: 0 :: 0xa0 :: currency :: 0x0e2f :: S) m G c)
    (reply : s.machine.returnData = output) (size : m.size = 256)
    (acceptedReply : output.length.toU256 = 0 ∨ 0x1f < output.length.toU256 ∧ m.wordAt 0 = 1)
    (gas : c + 94 ≤ G) (room : S.length + 13 < 1024) :
    ∃ out, RunKeeps ⟨0x3342, ctx, s⟩ (.ok (.finished [] out)) (CallView.CallsAre · []) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 94) := by
  let noData := U256.eqCheck output.length.toU256 0
  let hasWord := U256.gtCheck output.length.toU256 0x1f
  let replyWord := m.wordAt 0
  let wordIsTrue := U256.eqCheck replyWord 1
  let trueWord := U256.and wordIsTrue hasWord
  let acceptedWord := U256.or trueWord noData
  have accepted : U256.and acceptedWord 1 = 1 := by
    dsimp only [acceptedWord, trueWord, wordIsTrue, replyWord, noData, hasWord]
    rcases acceptedReply with empty | ⟨long, val⟩
    · rw [empty, show U256.eqCheck 0 0 = 1 by decide +kernel,
        show U256.gtCheck 0 0x1f = 0 by decide +kernel]
      unfold U256.eqCheck
      split <;> decide +kernel
    · have nonempty : output.length.toU256 ≠ 0 := by
        intro zero
        rw [zero] at long
        exact (by decide : ¬ (0x1f : U256) < 0) long
      rw [U256.eqCheck_eq_zero_iff.mpr nonempty, val, show U256.eqCheck 1 1 = 1 by decide +kernel]
      rw [U256.gtCheck, ite_eq_left long]
      decide +kernel
  let first := m.write 0xa0 (0 : U256).toBytes
  let second := first.write 0xc0 (0 : U256).toBytes
  let cleared := second.write 0xe0 (0 : U256).toBytes
  have firstSize : first.size = 256 := (size_mstore size (by decide) 0xa0 0).trans (by decide)
  have secondSize : second.size = 256 := (size_mstore firstSize (by decide) 0xc0 0).trans (by decide)
  have replyIn : memorySizeAfterAccess m.size 0 32 = m.size := by rw [size]; decide
  have storeFirst : Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses m.size [(0xa0, 32)]) -
      calculateMemoryGasCost m.size) = 3 := by rw [size]; decide
  have storeSecond : Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses first.size [(0xc0, 32)]) -
      calculateMemoryGasCost first.size) = 3 := by rw [firstSize]; decide
  have storeThird : Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses second.size [(0xe0, 32)]) -
      calculateMemoryGasCost second.size) = 3 := by rw [secondSize]; decide
  have reachesStop : Reach ⟨0x3342, ctx, s⟩ fun r => r.pc = 0x0e2f ∧ r.context = ctx ∧
      Sh W r.state S cleared G (c + 93) := by
    refine take_erc20ReplyFlags hc h reply (by omega) (by omega) fun _ h13 => ?_
    refine h13.push hc (pc := 0x3348) [0x01]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      1 (c + 16) rfl (by omega) fun _ h16 => ?_
    refine h16.dup hc (pc := 0x334a) 5 (v := 0) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) (c + 19) (by omega) fun _ h19 => ?_
    refine h19.mload hc (pc := 0x334b) (nextAt_trie (by decide +kernel)) replyIn
      (by omega) (by simp only [List.length_cons]; omega) replyWord rfl (c + 22) (by omega) fun _ h22 => ?_
    refine h22.bin hc (pc := 0x334c) (op := .eq) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) wordIsTrue rfl (c + 25) (by omega) fun _ h25 => ?_
    refine h25.bin hc (pc := 0x334d) (op := .and) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) trueWord rfl (c + 28) (by omega) fun _ h28 => ?_
    refine h28.bin hc (pc := 0x334e) (op := .or) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) acceptedWord rfl (c + 31) (by omega) fun _ h31 => ?_
    refine h31.bin hc (pc := 0x334f) (op := .and) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) 1 accepted (c + 34) (by omega) fun _ h34 => ?_
    refine h34.swap hc (pc := 0x3350) 2 (S' := 0xa0 :: 0x40 :: 0 :: 1 :: currency :: 0xe2f :: S) rfl
      (nextAt_trie (by decide +kernel)) (by omega) (c + 37) (by omega) fun _ h37 => ?_
    refine h37.dup hc (pc := 0x3351) 2 (v := 0) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) (c + 40) (by omega) fun _ h40 => ?_
    refine h40.dup hc (pc := 0x3352) 1 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) (c + 43) (by omega) fun _ h43 => ?_
    refine h43.mstore hc (pc := 0x3353) (nextAt_trie (by decide +kernel)) (k := 3) storeFirst
      (by omega) (c + 46) (by omega) fun _ h46 => ?_
    refine h46.dup hc (pc := 0x3354) 2 (v := 0) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) (c + 49) (by omega) fun _ h49 => ?_
    refine h49.push hc (pc := 0x3355) [0x20]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x20 (c + 52) rfl (by omega) fun _ h52 => ?_
    refine h52.dup hc (pc := 0x3357) 2 (v := 0xa0) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) (c + 55) (by omega) fun _ h55 => ?_
    refine h55.bin hc (pc := 0x3358) (op := .add) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) 0xc0 rfl (c + 58) (by omega) fun _ h58 => ?_
    refine h58.mstore hc (pc := 0x3359) (nextAt_trie (by decide +kernel)) (k := 3) storeSecond
      (by omega) (c + 61) (by omega) fun _ h61 => ?_
    refine h61.bin hc (pc := 0x335a) (op := .add) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) 0xe0 rfl (c + 64) (by omega) fun _ h64 => ?_
    refine h64.mstore hc (pc := 0x335b) (nextAt_trie (by decide +kernel)) (k := 3) storeThird
      (by omega) (c + 67) (by omega) fun _ h67 => ?_
    refine h67.un hc (pc := 0x335c) (op := .iszero) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) 0 (by decide +kernel) (c + 70) (by omega) fun _ h70 => ?_
    refine h70.push hc (pc := 0x335d) [0x33, 0x63]
      (by decide) (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by simp only [List.length_cons]; omega)
      0x3363 (c + 73) rfl (by omega) fun _ h73 => ?_
    refine h73.jumpi_fall hc (pc := 0x3360) (jumpAt_trie (by decide +kernel)) (by omega)
      (c + 83) (by omega) fun _ h83 => ?_
    refine h83.pop hc (pc := 0x3361) (nextAt_trie (by decide +kernel)) (by omega) (c + 85) (by omega) fun _ h85 => ?_
    refine h85.jump hc (pc := 0x3362) (jumpAt_trie (by decide +kernel)) (by decide +kernel)
      (by omega) 0x0e2f (c + 93) rfl (by omega) fun _ h93 => ?_
    exact Reach.here ⟨rfl, rfl, h93⟩
  obtain ⟨⟨pc, actual, state⟩, ⟨path⟩, atStop, sameContext, ready⟩ := reachesStop
  change pc = 0x0e2f at atStop
  change actual = ctx at sameContext
  subst pc
  subst actual
  obtain ⟨out, tail, world, left⟩ := take_stopAfterTransferKeeps hc ready (by omega)
  exact ⟨out, RunKeeps.prefix path tail, world, left⟩

/-- A successful ERC-20 child with empty return data or a leading true
word reaches the take's successful STOP in 94 caller gas. -/
theorem take_erc20TransferReply {ctx : CallContext} {s : Frame.State} {W : World}
    {currency : U256} {S : List U256} {m : Memory} {G c : Nat} {output : Bytes}
    (hc : ctx.code = code) (h : Sh W s (1 :: 0x40 :: 0 :: 0xa0 :: currency :: 0x0e2f :: S) m G c)
    (reply : s.machine.returnData = output) (size : m.size = 256)
    (acceptedReply : output.length.toU256 = 0 ∨ 0x1f < output.length.toU256 ∧ m.wordAt 0 = 1)
    (gas : c + 94 ≤ G) (room : S.length + 13 < 1024) :
    ∃ out, Nonempty (Frame.Run ⟨0x3342, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - (c + 94) :=
  let ⟨out, keeps, world, left⟩ := take_erc20TransferReplyKeeps hc h reply size acceptedReply gas room
  ⟨out, keeps.nonempty, world, left⟩

/-- With a positive amount equal to the queried transient credit, the
fresh PoolManager take consumes that credit and reaches its transfer arm. -/
theorem take_callPosted {f : Frame} {a : Address} {currency recipient amount : U256}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code) (fork : WalkRules f.message.context.block.fork)
    (noValue : f.message.context.value = 0) (notStatic : f.message.context.isStatic = false)
    (packet : f.message.context.calldata = takePacket currency recipient amount)
    (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (unlocked : lockFlag f.checkpoint.world f.message.context ≠ 0)
    (positive : amount ≠ 0) (fits : amount.toNat < 2 ^ 127)
    (distinct : deltaSlotU256 f.message.context.caller.toU256 currency ≠ countSlotU256)
    (credit : ((f.checkpoint.world.transientStorage.getD f.message.context.recipient .empty).get
      (deltaSlotU256 f.message.context.caller.toU256 currency)) = amount)
    (gas : 1240 ≤ f.message.gas) :
    let key := deltaSlotU256 f.message.context.caller.toU256 currency
    let posted := takePostedWorld f.checkpoint.world f.message.context.recipient key
    ∃ running, enter f = .run running ∧
      Reach running fun r => r.pc = 0x31f8 ∧ r.context = f.message.context ∧
        ∃ memory, memory.size = 96 ∧ memory.wordAt 0x40 = 0xa0 ∧
          Sh posted r.state [currency, recipient, amount, 0x0e2f, 0x0b0d9c09] memory
            f.message.gas 1240 := by
  have fitsWord : amount < (0x80000000000000000000000000000000 : U256) :=
    U256.lt_iff_toNat_lt_toNat.mpr fits
  have debitSigned : U256.signextend 0xf (0 - amount) = 0 - amount := clear_neg_signextend fits
  have amountSigned : U256.signextend 0xf amount = amount := clear_amount_signextend fits
  have debitNonzero : (0 - amount : U256) ≠ 0 := by
    intro zero
    have recovered := clear_add_neg amount
    rw [zero] at recovered
    apply positive
    apply U256.toNat_inj
    have zeroNat := congrArg U256.toNat recovered
    rw [U256.toNat_add, U256.toNat_zero, Nat.add_zero, Nat.lowBits,
      Nat.mod_eq_of_lt amount.toNat_lt] at zeroNat
    exact zeroNat
  obtain ⟨running, entered, debit⟩ :=
    take_callDebitEntry kind callee notPrecompile hc fork noValue packet canonicalCurrency
      canonicalRecipient unlocked fitsWord (by omega)
  refine ⟨running, entered, debit.trans ?_⟩
  rintro ⟨pc, context, state⟩ ⟨atDebit, sameContext, ready⟩
  change pc = 0x30f0 at atDebit
  change context = f.message.context at sameContext
  subst pc
  subst context
  have normalize : U256.signextend 0xf (0 - U256.signextend 0xf amount) = 0 - amount := by
    rw [amountSigned, debitSigned]
  have ready := ready.stack_eq (by rw [normalize])
  have signNonzero : U256.signextend 0xf (0 - amount) ≠ 0 := by rw [debitSigned]; exact debitNonzero
  have key := take_debitKey hc fork ready signNonzero (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)
  refine key.trans ?_
  rintro ⟨pc, context, state⟩ ⟨atKey, sameContext, size, pointer, ready⟩
  change pc = 0x3126 at atKey
  change context = f.message.context at sameContext
  subst pc
  subst context
  have ready := ready.stack_eq (by rw [debitSigned])
  refine (take_postExactCredit hc fork notStatic ready credit fits distinct (by omega)
    (by simp only [List.length_cons, List.length_nil]; decide)).mono ?_
  intro state ⟨atTransfer, sameContext, posted⟩
  exact ⟨atTransfer, sameContext, _, size, pointer.trans (by decide +kernel), posted⟩

/-- **The message of a take's transfer**, sent from the take's context `ctx`: a plain, non-static
call to the account its code runs as, from the manager (`ctx.recipient`); for the native currency
(`0`) it carries `amount` to `recipient` with no input, and for a token it calls the token
`currency` with no value on `transfer(recipient, amount)`'s input. -/
def TakeTransferMessage (ctx : CallContext) (currency recipient amount : U256) (m : Message) : Prop :=
  m.kind = .call ∧ m.target = some m.context.recipient ∧ m.context.isStatic = false ∧
  m.context.caller = ctx.recipient ∧
  if currency = 0 then
    m.context.recipient = recipient.toAddress ∧ m.context.value = amount ∧ m.context.calldata = []
  else
    m.context.recipient = currency.toAddress ∧ m.context.value = 0 ∧
      m.context.calldata = takeTransferPacket recipient amount

/-- **The transfer the take frame `take` spawns** for the currency word `currency`: its message is
the take's transfer (`TakeTransferMessage`) for the recipient and amount the take's call data
carries. -/
def TakeSpawn (take : Frame) (currency : U256) (m : Message) : Prop :=
  ∃ recipient amount, take.message.context.calldata = takePacket currency recipient amount ∧
    TakeTransferMessage take.message.context currency recipient amount m

/-- An actual transfer child can settle at entry or execute a frame before settling. -/
def TakeTransferSettles (child : Frame) (result : Frame.Result) : Prop :=
  enter child = .done (.ok result) ∨
    ∃ running raw, enter child = .run running ∧
      Nonempty (Frame.Run running (.exit (.ok raw))) ∧ settle child raw = .ok result

private theorem take_followTransfer {r : Frame.Running} {child : Frame} {pending : Pending}
    {pc : Nat} {resumed : Frame.State} {result : Frame.Result} {last : Frame.Run.End}
    (spawn : step r = .ok (.spawn child pending pc))
    (settled : TakeTransferSettles child result)
    (restart : resumeCaller r.context.block.rules child pending (.ok result) = .ok resumed)
    (tail : Frame.Run ⟨pc, r.context, resumed⟩ last) :
    Nonempty (Frame.Run r last) := by
  rcases settled with finished | ⟨running, raw, entered, ⟨run⟩, resultEq⟩
  · exact ⟨.callDone spawn finished restart tail⟩
  · have resumeRaw : resumeCaller r.context.block.rules child pending
        (.ok raw >>= settle child) = .ok resumed := by
      change resumeCaller r.context.block.rules child pending (settle child raw) = .ok resumed
      rw [resultEq]
      exact restart
    exact ⟨.callRan spawn entered run resumeRaw tail⟩

/-- `take_finishNativeSpawn`, keeping the take's one call: the transfer, with its message. -/
theorem take_finishNativeSpawnKeeps {r : Frame.Running} {child : Frame} {W : World}
    {recipient : U256} {S : List U256} {returnedGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : r.context.code = code) (fork : WalkRules r.context.block.fork)
    (spawn : step r = .ok (.spawn child ⟨.call 0 0, false⟩ 0x3223))
    (checkpoint : child.checkpoint.stack = recipient :: 0x0e2f :: S)
    (settled : TakeTransferSettles child (.success output returnedGas meter W sub trail))
    (gas : 27 ≤ child.checkpoint.gasLeft + returnedGas) (room : S.length + 4 < 1024) :
    ∃ out, RunKeeps r (.ok (.finished [] out)) (CallView.CallsAre · [fun made inside => made.caller = some r.context ∧ made.message = child.message ∧
        CallItemOf child made inside]) ∧
      out.world = W ∧ out.machine.gasLeft = child.checkpoint.gasLeft + returnedGas - 27 := by
  obtain ⟨resumed, restart, ready, _⟩ :=
    take_resumeSuccessfulTransfer (capacity := 0) (output := output) (meter := meter) (sub := sub)
      (trail := trail) (returnedGas := returnedGas) (W := W) fork checkpoint
      (by simp only [List.length_cons]; omega)
  obtain ⟨out, tail, world, left⟩ := take_nativeTransferReplyKeeps hc ready gas room
  exact ⟨out, RunKeeps.settledAre spawn settled restart tail, world, left⟩

/-- A settled native child resumes the deployed take, which stops
successfully with the world returned by that child. -/
theorem take_finishNativeSpawn {r : Frame.Running} {child : Frame} {W : World}
    {recipient : U256} {S : List U256} {returnedGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : r.context.code = code) (fork : WalkRules r.context.block.fork)
    (spawn : step r = .ok (.spawn child ⟨.call 0 0, false⟩ 0x3223))
    (checkpoint : child.checkpoint.stack = recipient :: 0x0e2f :: S)
    (settled : TakeTransferSettles child (.success output returnedGas meter W sub trail))
    (gas : 27 ≤ child.checkpoint.gasLeft + returnedGas) (room : S.length + 4 < 1024) :
    ∃ out, Nonempty (Frame.Run r (.exit (.ok (.finished [] out)))) ∧
      out.world = W ∧ out.machine.gasLeft = child.checkpoint.gasLeft + returnedGas - 27 :=
  let ⟨out, keeps, world, left⟩ := take_finishNativeSpawnKeeps hc fork spawn checkpoint settled gas room
  ⟨out, keeps.nonempty, world, left⟩

/-- `take_finishERC20Spawn`, keeping the take's one call: the transfer, with its message. -/
theorem take_finishERC20SpawnKeeps {r : Frame.Running} {child : Frame} {W : World}
    {currency : U256} {S : List U256} {returnedGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : r.context.code = code) (fork : WalkRules r.context.block.fork)
    (spawn : step r = .ok (.spawn child ⟨.call 0 32, false⟩ 0x3342))
    (checkpoint : child.checkpoint.stack = 0x40 :: 0 :: 0xa0 :: currency :: 0x0e2f :: S)
    (settled : TakeTransferSettles child (.success output returnedGas meter W sub trail))
    (paid : child.checkpoint.memory.size = 256)
    (width : output.length < 2 ^ 256)
    (accepted : output.length = 0 ∨ 32 ≤ output.length ∧ Bytes.toU256 (output.take 32) = 1)
    (gas : 94 ≤ child.checkpoint.gasLeft + returnedGas) (room : S.length + 13 < 1024) :
    ∃ out, RunKeeps r (.ok (.finished [] out)) (CallView.CallsAre · [fun made inside => made.caller = some r.context ∧ made.message = child.message ∧
        CallItemOf child made inside]) ∧
      out.world = W ∧ out.machine.gasLeft = child.checkpoint.gasLeft + returnedGas - 94 := by
  obtain ⟨resumed, restart, ready, reply⟩ :=
    take_resumeSuccessfulTransfer (capacity := 32) (output := output) (meter := meter) (sub := sub)
      (trail := trail) (returnedGas := returnedGas) (W := W) fork checkpoint
      (by simp only [List.length_cons]; omega)
  let encoded := child.checkpoint.memory.write 0 (output.take 32)
  have short : (output.take 32).length ≤ 32 := by rw [List.length_take]; exact Nat.min_le_left _ _
  have inside : memorySizeAfterAccess 256 0 (output.take 32).length = 256 := by
    unfold memorySizeAfterAccess
    split
    · rfl
    · have le : ceilDiv (0 + (output.take 32).length) 32 ≤ 8 := by
        unfold ceilDiv
        split <;> omega
      rw [show ceilDiv 256 32 = 8 by decide, Nat.max_eq_left le]
  have size : encoded.size = 256 :=
    size_write_of_inside paid (by decide) 0 (output.take 32) inside
  have valid : output.length.toU256 = 0 ∨ 0x1f < output.length.toU256 ∧ encoded.wordAt 0 = 1 := by
    rcases accepted with empty | ⟨length, truth⟩
    · exact .inl (by rw [empty]; rfl)
    · have hasWord : (output.take 32).length = 32 := by
        rw [List.length_take, Nat.min_eq_left length]
      refine .inr ⟨?_, ?_⟩
      · apply U256.lt_iff_toNat_lt_toNat.mpr
        rw [U256.toNat_toU256_of_lt width]
        exact length
      · change Bytes.toU256 (encoded.read 0 32).1 = 1
        have bytes : (encoded.read 0 32).1 = output.take 32 := by
          simpa only [hasWord] using Memory.read_write_exact child.checkpoint.memory 0 (output.take 32)
        rw [bytes]
        exact truth
  obtain ⟨out, tail, world, left⟩ := take_erc20TransferReplyKeeps hc ready reply size valid gas room
  exact ⟨out, RunKeeps.settledAre spawn settled restart tail, world, left⟩

/-- A settled ERC-20 child whose output the deployed take accepts
resumes the take and stops with that child's world. -/
theorem take_finishERC20Spawn {r : Frame.Running} {child : Frame} {W : World}
    {currency : U256} {S : List U256} {returnedGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (hc : r.context.code = code) (fork : WalkRules r.context.block.fork)
    (spawn : step r = .ok (.spawn child ⟨.call 0 32, false⟩ 0x3342))
    (checkpoint : child.checkpoint.stack = 0x40 :: 0 :: 0xa0 :: currency :: 0x0e2f :: S)
    (settled : TakeTransferSettles child (.success output returnedGas meter W sub trail))
    (paid : child.checkpoint.memory.size = 256)
    (width : output.length < 2 ^ 256)
    (accepted : output.length = 0 ∨ 32 ≤ output.length ∧ Bytes.toU256 (output.take 32) = 1)
    (gas : 94 ≤ child.checkpoint.gasLeft + returnedGas) (room : S.length + 13 < 1024) :
    ∃ out, Nonempty (Frame.Run r (.exit (.ok (.finished [] out)))) ∧
      out.world = W ∧ out.machine.gasLeft = child.checkpoint.gasLeft + returnedGas - 94 :=
  let ⟨out, keeps, world, left⟩ := take_finishERC20SpawnKeeps hc fork spawn checkpoint settled paid width accepted gas room
  ⟨out, keeps.nonempty, world, left⟩

/-- **The take's transfer call**, at the take's own level: made in the take's context `ctx`, a
plain call sent by the manager; for the native currency (`0`) it pays `amount` to `recipient`
with no input, and for a token it calls the token `currency` with no value on
`transfer(recipient, amount)`'s input. The item is that of the nested frame the take spawned, whose
checkpoint world is `W` (`CallItemOf`: the world it starts in, its result, and inside it exactly
what the nested run tried, or nothing when the callee's code did not run). -/
def TakeTransferCall (ctx : CallContext) (currency recipient amount : U256) (W : World)
    (made : CallView.Call) (inside : List CallView.Item) : Prop :=
  (∃ nested : Frame, made.message = nested.message ∧ nested.checkpoint.world = W ∧
    CallItemOf nested made inside ∧
    made.message.target = some made.message.context.recipient ∧ made.message.transfersValue = true ∧
    made.message.context.isStatic = false ∧ CallView.succeeded made.result = true) ∧
  made.caller = some ctx ∧ made.message.kind = .call ∧
  made.message.context.caller = ctx.recipient ∧
  if currency = 0 then
    made.message.context.recipient = recipient.toAddress ∧ made.message.context.value = amount ∧
      made.message.context.calldata = []
  else
    made.message.context.recipient = currency.toAddress ∧ made.message.context.value = 0 ∧
      made.message.context.calldata = takeTransferPacket recipient amount

/-- Gas forwarded to the recorded payment and its remaining call depth. The charge `spent`
is what the executing take used before entering its transfer routine. -/
def TakeTransferBounds (ctx : CallContext) (currency : U256) (grant spent : Nat)
    (made : CallView.Call) : Prop :=
  (if currency = 0 then except64th (grant - (spent + 36661)) + 2300
    else except64th (grant - (spent + 2739))) ≤ made.message.gas ∧
  made.message.context.depthLeft = ctx.depthLeft - 1

/-- The bounds on the take's one transfer apply to its raw call item. -/
theorem TakeTransferBounds.of_mem {ctx : CallContext} {currency : U256} {grant spent : Nat}
    {items : List CallView.Item}
    (record : CallView.CallsAre (CallView.calls items)
      [fun made _ => TakeTransferBounds ctx currency grant spent made])
    {made : CallView.Call} {inside : List CallView.Item} {after : World}
    (member : CallView.Item.call made inside after ∈ items) :
    TakeTransferBounds ctx currency grant spent made := by
  induction items with
  | nil => exact (List.not_mem_nil member).elim
  | cons item rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact record.1
    · cases item with
      | step => exact ih record later
      | call =>
        have empty := record.2
        clear ih record member
        induction rest with
        | nil => exact (List.not_mem_nil later).elim
        | cons item rest ih =>
          cases item with
          | step =>
            rcases List.mem_cons.mp later with impossible | later
            · cases impossible
            · exact ih later empty
          | call => exact empty.elim

/-- **The take's transfer bounds at tariff `T`**: `TakeTransferBounds` with an ether transfer
forwarded at least what is left after a send charged at most `T` (`36661 - (36600 - T)` of the
take's own steps and the send's charge before its 64th rule). -/
def TakeTransferBoundsAt (ctx : CallContext) (currency : U256) (grant spent T : Nat)
    (made : CallView.Call) : Prop :=
  (if currency = 0 then except64th (grant - (spent + 36661 - (36600 - T))) + 2300
    else except64th (grant - (spent + 2739))) ≤ made.message.gas ∧
  made.message.context.depthLeft = ctx.depthLeft - 1

/-- The bounds at any tariff give the worst tariff's. -/
theorem TakeTransferBoundsAt.weaken {ctx : CallContext} {currency : U256} {grant spent T : Nat}
    {made : CallView.Call} (h : TakeTransferBoundsAt ctx currency grant spent T made) :
    TakeTransferBounds ctx currency grant spent made := by
  obtain ⟨floor, depth⟩ := h
  refine ⟨?_, depth⟩
  by_cases native : currency = 0
  · rw [ite_eq_left native] at floor ⊢
    exact (Nat.add_le_add_right (except64th_mono (by omega)) 2300).trans floor
  · rw [ite_eq_right native] at floor ⊢
    exact floor

/-- A token transfer's bounds are its bounds at every tariff. -/
theorem TakeTransferBoundsAt.of_token {ctx : CallContext} {currency : U256} {grant spent T : Nat}
    {made : CallView.Call} (h : TakeTransferBounds ctx currency grant spent made) (token : currency ≠ 0) :
    TakeTransferBoundsAt ctx currency grant spent T made := by
  obtain ⟨floor, depth⟩ := h
  refine ⟨?_, depth⟩
  rw [ite_eq_right token] at floor ⊢
  exact floor

theorem TakeTransferBoundsAt.of_mem {ctx : CallContext} {currency : U256} {grant spent T : Nat}
    {items : List CallView.Item}
    (record : CallView.CallsAre (CallView.calls items)
      [fun made _ => TakeTransferBoundsAt ctx currency grant spent T made])
    {made : CallView.Call} {inside : List CallView.Item} {after : World}
    (member : CallView.Item.call made inside after ∈ items) :
    TakeTransferBoundsAt ctx currency grant spent T made := by
  induction items with
  | nil => exact (List.not_mem_nil member).elim
  | cons item rest ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact record.1
    · cases item with
      | step => exact ih record later
      | call =>
        have empty := record.2
        clear ih record member
        induction rest with
        | nil => exact (List.not_mem_nil later).elim
        | cons item rest ih =>
          cases item with
          | step =>
            rcases List.mem_cons.mp later with impossible | later
            · cases impossible
            · exact ih later empty
          | call => exact empty.elim

/-- The result communicated by the actual nested transfer call. -/
structure TakeTransferReturn (child : Frame) (postWorld : World → Prop) where
  output : Bytes
  gas : Nat
  meter : StateGasMeter
  world : World
  sub : Substate
  trail : Trail
  settled : TakeTransferSettles child (.success output gas meter world sub trail)
  post : postWorld world

/-- The call record and the transfer's settled frame give the same result. -/
theorem TakeTransferReturn.recorded {child : Frame} {made : CallView.Call} {inside : List CallView.Item}
    {P : World → Prop} (result : TakeTransferReturn child P) (item : CallItemOf child made inside) :
    made.result = .ok (.success result.output result.gas result.meter result.world result.sub result.trail) := by
  rcases item with ⟨_, enterDone, _, _⟩ | ⟨_, running, raw, run, enterRan, _, recorded, _⟩
  · rcases result.settled with done | ⟨_, _, ran, _⟩
    · exact Frame.Entry.done.inj (enterDone.symm.trans done)
    · cases enterDone.symm.trans ran
  · rcases result.settled with done | ⟨other, _, entered, ⟨actual⟩, settled⟩
    · cases enterRan.symm.trans done
    · cases Frame.Entry.run.inj (enterRan.symm.trans entered)
      cases Frame.Run.exit_unique run actual
      exact recorded.trans settled

/-- `take_nativeTransferRunKeeps` with the send's tariff at most `T` at the `CALL` (`tariffAt`,
needed only below the worst `36600`): the take needs `38389 - (36600 - T)` and keeps the
correspondingly larger remainder; the transfer is forwarded at least
`except64th (G - (c + 36661 - (36600 - T))) + 2300`. -/
private theorem take_nativeTransferRunKeepsAt {postWorld : World → Prop} {ctx : CallContext}
    {s : Frame.State} {W : World} {recipient amount : U256} {S : List U256} {m : Memory}
    {G c spend T : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (0 :: recipient :: amount :: 0x0e2f :: S) m G c)
    (notStatic : ctx.isStatic = false) (nonzero : amount ≠ 0)
    (depth : ctx.depthLeft ≠ 0) (funds : ¬ (W.state.get ctx.recipient).balance < amount)
    (tariffAt : T < 36600 → ∀ r : Frame.Running, Nonempty (Frame.Run.Prefix ⟨0x31f8, ctx, s⟩ r) →
      r.pc = 0x3222 → r.state.world = W → takeNativeTariff ctx r.state recipient.toAddress ≤ T)
    (gas : c + 38389 - (36600 - T) ≤ G) (width : G < 2 ^ 256) (room : S.length + 10 < 1024)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x31f8, ctx, s⟩ site) →
      site.pc = 0x3222 → step site = .ok (.spawn child ⟨.call 0 0, false⟩ 0x3223) →
      child.checkpoint.world = W →
      except64th (G - (c + 36661 - (36600 - T))) + 2300 ≤ child.message.gas →
      child.message.gas ≤ G + 2300 →
      child.message.context.depthLeft = ctx.depthLeft - 1 →
      child.message.context.isStatic = false →
      TakeTransferMessage ctx 0 recipient amount child.message →
      ∃ result : TakeTransferReturn child postWorld, child.message.gas ≤ result.gas + spend) :
    ∃ out, RunKeeps ⟨0x31f8, ctx, s⟩ (.ok (.finished [] out))
      (CallView.CallsAre · [fun made inside => TakeTransferCall ctx 0 recipient amount W made inside ∧
        TakeTransferBoundsAt ctx 0 G c T made]) ∧
      postWorld out.world ∧ G - (c + 34388 - (36600 - T)) - spend ≤ out.machine.gasLeft := by
  let T' := if T < 36600 then T else 36600
  have capT : T' ≤ 36600 := by dsimp only [T']; split <;> omega
  have relT : c + 61 + T' = c + 36661 - (36600 - T) := by dsimp only [T']; split <;> omega
  obtain ⟨⟨pc, actual, state⟩, ⟨pre⟩, atCall, sameContext, sameWorld, left, bounded, _, spawned⟩ :=
    take_nativeTransferCallWithWorldAt (T := T') hc fork h notStatic nonzero depth funds
      (fun r path atCall world => by
        by_cases below : T < 36600
        · have := tariffAt below r path atCall world
          dsimp only [T']
          rw [if_pos below]
          exact this
        · dsimp only [T']
          rw [if_neg below]
          exact takeNativeTariff_le fork r.state recipient.toAddress)
      (by omega) width (by omega)
  change pc = 0x3222 at atCall
  change actual = ctx at sameContext
  subst pc
  subst actual
  let tariff := takeNativeTariff ctx state recipient.toAddress
  let forwarded := except64th (G - (c + 61) - tariff)
  let child : Frame :=
    ⟨takeNativeMessage ctx state recipient.toAddress (forwarded + Gas.callStipend) amount,
      takeNativeCheckpoint ctx state recipient.toAddress (recipient :: 0x0e2f :: S) (forwarded + tariff)⟩
  have stepEq : step ⟨0x3222, ctx, state⟩ = .ok (.spawn child ⟨.call 0 0, false⟩ 0x3223) := spawned
  have checkpointWorld : child.checkpoint.world = W := sameWorld
  change tariff ≤ T' at bounded
  have gasFloor : except64th (G - (c + 36661 - (36600 - T))) + 2300 ≤ child.message.gas := by
    change _ ≤ forwarded + Gas.callStipend
    exact Nat.add_le_add_right (except64th_mono (by omega)) 2300
  have gasUpper : child.message.gas ≤ G + 2300 := by
    change forwarded + Gas.callStipend ≤ G + 2300
    have fwdLe : forwarded ≤ G - (c + 61) - tariff := except64th_le _
    change forwarded + 2300 ≤ G + 2300
    omega
  have childDepth : child.message.context.depthLeft = ctx.depthLeft - 1 := rfl
  have childStatic : child.message.context.isStatic = false := by
    change (false || ctx.isStatic) = false
    simp only [Bool.false_or, notStatic]
  obtain ⟨result, spendCap⟩ :=
    success _ child ⟨pre⟩ rfl stepEq checkpointWorld gasFloor gasUpper childDepth childStatic
      ⟨rfl, rfl, childStatic, rfl, ite_eq_left rfl ▸ ⟨rfl, rfl, rfl⟩⟩
  have reserve : 27 ≤ child.checkpoint.gasLeft + result.gas := by
    change 27 ≤ state.machine.gasLeft - (forwarded + tariff) + result.gas
    change state.machine.gasLeft = G - (c + 61) at left
    rw [left]
    unfold forwarded except64th
    omega
  obtain ⟨out, suffix, world, leftGas⟩ :=
    take_finishNativeSpawnKeeps hc fork stepEq rfl result.settled reserve (by omega)
  have outGas : G - (c + 34388 - (36600 - T)) - spend ≤ out.machine.gasLeft := by
    rw [leftGas]
    change G - (c + 34388 - (36600 - T)) - spend ≤
      state.machine.gasLeft - (forwarded + tariff) + result.gas - 27
    change state.machine.gasLeft = G - (c + 61) at left
    change forwarded + 2300 ≤ result.gas + spend at spendCap
    have fwdLe : forwarded ≤ G - (c + 61) - tariff := except64th_le _
    rw [left]
    omega
  exact ⟨out, RunKeeps.prefix pre (suffix.mono fun _ hL => CallView.CallsAre.mono
    (.cons (fun made _ h => by
      have ok : CallView.succeeded made.result = true := by rw [result.recorded h.2.2]; rfl
      refine ⟨⟨⟨child, h.2.1, checkpointWorld, h.2.2, ?_, ?_, ?_, ok⟩, h.1, ?_⟩, ?_⟩
      · rw [h.2.1]; rfl
      · rw [h.2.1]; rfl
      · rw [h.2.1]; exact childStatic
      · rw [h.2.1]
        exact ⟨rfl, rfl, ite_eq_left rfl ▸ ⟨rfl, rfl, rfl⟩⟩
      · unfold TakeTransferBoundsAt
        rw [h.2.1, ite_eq_left rfl]
        exact ⟨gasFloor, childDepth⟩) .nil) hL),
    world.symm ▸ result.post, outGas⟩

private theorem take_nativeTransferRunKeeps {postWorld : World → Prop} {ctx : CallContext} {s : Frame.State} {W : World}
    {recipient amount : U256} {S : List U256} {m : Memory} {G c spend : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (0 :: recipient :: amount :: 0x0e2f :: S) m G c)
    (notStatic : ctx.isStatic = false) (nonzero : amount ≠ 0)
    (depth : ctx.depthLeft ≠ 0) (funds : ¬ (W.state.get ctx.recipient).balance < amount)
    (gas : c + 38389 ≤ G) (width : G < 2 ^ 256) (room : S.length + 10 < 1024)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x31f8, ctx, s⟩ site) →
      site.pc = 0x3222 → step site = .ok (.spawn child ⟨.call 0 0, false⟩ 0x3223) →
      child.checkpoint.world = W →
      except64th (G - (c + 36661)) + 2300 ≤ child.message.gas →
      child.message.gas ≤ G + 2300 →
      child.message.context.depthLeft = ctx.depthLeft - 1 →
      child.message.context.isStatic = false →
      TakeTransferMessage ctx 0 recipient amount child.message →
      ∃ result : TakeTransferReturn child postWorld, child.message.gas ≤ result.gas + spend) :
    ∃ out, RunKeeps ⟨0x31f8, ctx, s⟩ (.ok (.finished [] out))
      (CallView.CallsAre · [fun made inside => TakeTransferCall ctx 0 recipient amount W made inside ∧
        TakeTransferBounds ctx 0 G c made]) ∧
      postWorld out.world ∧ G - (c + 34388) - spend ≤ out.machine.gasLeft :=
  let ⟨out, keeps, post, outGas⟩ := take_nativeTransferRunKeepsAt (T := 36600) hc fork h notStatic nonzero
    depth funds (fun lt => absurd lt (Nat.lt_irrefl _)) gas width room success
  ⟨out, keeps.mono fun _ hL => CallView.CallsAre.mono (.cons (fun _ _ h => ⟨h.1, h.2.weaken⟩) .nil) hL,
    post, outGas⟩

/-- Starting at the native transfer routine, execute a successful nested
transfer and continue to the take's actual STOP. The caller retains a
sufficient reserve to finish even when the child returns no gas. -/
private theorem take_nativeTransferRun {postWorld : World → Prop} {ctx : CallContext} {s : Frame.State} {W : World}
    {recipient amount : U256} {S : List U256} {m : Memory} {G c spend : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (0 :: recipient :: amount :: 0x0e2f :: S) m G c)
    (notStatic : ctx.isStatic = false) (nonzero : amount ≠ 0)
    (depth : ctx.depthLeft ≠ 0) (funds : ¬ (W.state.get ctx.recipient).balance < amount)
    (gas : c + 38389 ≤ G) (width : G < 2 ^ 256) (room : S.length + 10 < 1024)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x31f8, ctx, s⟩ site) →
      site.pc = 0x3222 → step site = .ok (.spawn child ⟨.call 0 0, false⟩ 0x3223) →
      child.checkpoint.world = W →
      except64th (G - (c + 36661)) + 2300 ≤ child.message.gas →
      child.message.gas ≤ G + 2300 →
      child.message.context.depthLeft = ctx.depthLeft - 1 →
      child.message.context.isStatic = false →
      ∃ result : TakeTransferReturn child postWorld, child.message.gas ≤ result.gas + spend) :
    ∃ out, Nonempty (Frame.Run ⟨0x31f8, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      postWorld out.world ∧ G - (c + 34388) - spend ≤ out.machine.gasLeft :=
  let ⟨out, keeps, post, outGas⟩ := take_nativeTransferRunKeeps hc fork h notStatic nonzero depth funds gas width room
    fun site child path atCall spawned world gasFloor gasUpper childDepth childStatic _ =>
      success site child path atCall spawned world gasFloor gasUpper childDepth childStatic
  ⟨out, keeps.nonempty, post, outGas⟩

private theorem take_erc20TransferRunKeeps {postWorld : World → Prop} {ctx : CallContext} {s : Frame.State} {W : World}
    {currency recipient amount : U256} {S : List U256} {m : Memory} {G c spend : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency :: recipient :: amount :: 0x0e2f :: S) m G c)
    (notStatic : ctx.isStatic = false)
    (nonzero : currency ≠ 0) (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (size : m.size = 96) (pointer : m.wordAt 0x40 = 0xa0)
    (depth : ctx.depthLeft ≠ 0)
    (ordinary : getDelegatedCodeAddress (W.state.get currency.toAddress).code = none)
    (gas : c + 8755 ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x31f8, ctx, s⟩ site) →
      site.pc = 0x3341 → step site = .ok (.spawn child ⟨.call 0 32, false⟩ 0x3342) →
      child.checkpoint.world = W →
      except64th (G - (c + 2739)) ≤ child.message.gas →
      child.message.gas ≤ G →
      child.message.context.depthLeft = ctx.depthLeft - 1 →
      child.message.context.isStatic = false →
      TakeTransferMessage ctx currency recipient amount child.message →
      ∃ result : TakeTransferReturn child postWorld,
        child.message.gas ≤ result.gas + spend ∧
        result.output.length < 2 ^ 256 ∧
        (result.output.length = 0 ∨ 32 ≤ result.output.length ∧ Bytes.toU256 (result.output.take 32) = 1)) :
    ∃ out, RunKeeps ⟨0x31f8, ctx, s⟩ (.ok (.finished [] out))
      (CallView.CallsAre · [fun made inside =>
        TakeTransferCall ctx currency recipient amount W made inside ∧ TakeTransferBounds ctx currency G c made]) ∧
      postWorld out.world ∧ G - (c + 2833) - spend ≤ out.machine.gasLeft := by
  obtain ⟨⟨pc, actual, state⟩, ⟨pre⟩, atCall, sameContext, sameWorld, left, paid, access, bounded, spawned⟩ :=
    take_erc20TransferCallWithWorld hc fork h nonzero canonicalCurrency canonicalRecipient size pointer
      depth ordinary (by omega) width (by omega)
  change pc = 0x3341 at atCall
  change actual = ctx at sameContext
  subst pc
  subst actual
  let forwarded := except64th (G - (c + 139) - access)
  let child : Frame :=
    ⟨callMessage ctx forwarded 0 ctx.recipient currency.toAddress currency.toAddress
        true false (takeTransferPacket recipient amount) (W.state.get currency.toAddress).code false,
      callCheckpoint state currency.toAddress (0x40 :: 0 :: 0xa0 :: currency :: 0x0e2f :: S)
        (forwarded + access) [(0xa0, 68), (0, 32)]⟩
  have stepEq : step ⟨0x3341, ctx, state⟩ = .ok (.spawn child ⟨.call 0 32, false⟩ 0x3342) := spawned
  have checkpointWorld : child.checkpoint.world = W := sameWorld
  have gasFloor : except64th (G - (c + 2739)) ≤ child.message.gas :=
    except64th_mono (by omega)
  have gasUpper : child.message.gas ≤ G :=
    (except64th_le _).trans (by omega)
  have childDepth : child.message.context.depthLeft = ctx.depthLeft - 1 := rfl
  have childStatic : child.message.context.isStatic = false := by
    change (false || ctx.isStatic) = false
    simp only [Bool.false_or, notStatic]
  obtain ⟨result, spendCap, outputWidth, accepted⟩ :=
    success _ child ⟨pre⟩ rfl stepEq checkpointWorld gasFloor gasUpper childDepth childStatic
      ⟨rfl, rfl, childStatic, rfl, ite_eq_right nonzero ▸ ⟨rfl, rfl, rfl⟩⟩
  have savedPaid : child.checkpoint.memory.size = 256 := by
    change ((state.machine.memory.extend 0xa0 68).extend 0 32).size = 256
    have inputPaid : memorySizeAfterAccess state.machine.memory.size 0xa0 68 =
        state.machine.memory.size := by rw [paid]; decide
    have outputPaid : memorySizeAfterAccess state.machine.memory.size 0 32 =
        state.machine.memory.size := by rw [paid]; decide
    rw [Memory.extend_eq_self inputPaid, Memory.extend_eq_self outputPaid, paid]
  have reserve : 94 ≤ child.checkpoint.gasLeft + result.gas := by
    change 94 ≤ state.machine.gasLeft - (forwarded + access) + result.gas
    change state.machine.gasLeft = G - (c + 139) at left
    rw [left]
    unfold forwarded except64th
    omega
  obtain ⟨out, suffix, world, leftGas⟩ :=
    take_finishERC20SpawnKeeps hc fork stepEq rfl result.settled savedPaid outputWidth accepted reserve (by omega)
  have outGas : G - (c + 2833) - spend ≤ out.machine.gasLeft := by
    rw [leftGas]
    change G - (c + 2833) - spend ≤ state.machine.gasLeft - (forwarded + access) + result.gas - 94
    change state.machine.gasLeft = G - (c + 139) at left
    change forwarded ≤ result.gas + spend at spendCap
    have fwdLe : forwarded ≤ G - (c + 139) - access := except64th_le _
    rw [left]
    omega
  exact ⟨out, RunKeeps.prefix pre (suffix.mono fun _ hL => CallView.CallsAre.mono
    (.cons (fun made _ h => by
      have ok : CallView.succeeded made.result = true := by rw [result.recorded h.2.2]; rfl
      refine ⟨⟨⟨child, h.2.1, checkpointWorld, h.2.2, ?_, ?_, ?_, ok⟩, h.1, ?_⟩, ?_⟩
      · rw [h.2.1]; rfl
      · rw [h.2.1]; rfl
      · rw [h.2.1]; exact childStatic
      · rw [h.2.1]
        exact ⟨rfl, rfl, ite_eq_right nonzero ▸ ⟨rfl, rfl, rfl⟩⟩
      · unfold TakeTransferBounds
        rw [h.2.1, ite_eq_right nonzero]
        exact ⟨gasFloor, childDepth⟩) .nil) hL),
    world.symm ▸ result.post, outGas⟩

/-- Starting at the ERC-20 transfer routine, execute a successful nested
transfer and continue to the take's actual STOP. -/
private theorem take_erc20TransferRun {postWorld : World → Prop} {ctx : CallContext} {s : Frame.State} {W : World}
    {currency recipient amount : U256} {S : List U256} {m : Memory} {G c spend : Nat}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (h : Sh W s (currency :: recipient :: amount :: 0x0e2f :: S) m G c)
    (notStatic : ctx.isStatic = false)
    (nonzero : currency ≠ 0) (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (size : m.size = 96) (pointer : m.wordAt 0x40 = 0xa0)
    (depth : ctx.depthLeft ≠ 0)
    (ordinary : getDelegatedCodeAddress (W.state.get currency.toAddress).code = none)
    (gas : c + 8755 ≤ G) (width : G < 2 ^ 256) (room : S.length + 16 < 1024)
    (success : ∀ site child, Nonempty (Frame.Run.Prefix ⟨0x31f8, ctx, s⟩ site) →
      site.pc = 0x3341 → step site = .ok (.spawn child ⟨.call 0 32, false⟩ 0x3342) →
      child.checkpoint.world = W →
      except64th (G - (c + 2739)) ≤ child.message.gas →
      child.message.gas ≤ G →
      child.message.context.depthLeft = ctx.depthLeft - 1 →
      child.message.context.isStatic = false →
      ∃ result : TakeTransferReturn child postWorld,
        child.message.gas ≤ result.gas + spend ∧
        result.output.length < 2 ^ 256 ∧
        (result.output.length = 0 ∨ 32 ≤ result.output.length ∧ Bytes.toU256 (result.output.take 32) = 1)) :
    ∃ out, Nonempty (Frame.Run ⟨0x31f8, ctx, s⟩ (.exit (.ok (.finished [] out)))) ∧
      postWorld out.world ∧ G - (c + 2833) - spend ≤ out.machine.gasLeft :=
  let ⟨out, keeps, post, outGas⟩ := take_erc20TransferRunKeeps hc fork h notStatic nonzero canonicalCurrency canonicalRecipient size pointer depth ordinary gas width room
    fun site child path atCall spawned world gasFloor gasUpper childDepth childStatic _ =>
      success site child path atCall spawned world gasFloor gasUpper childDepth childStatic
  ⟨out, keeps.nonempty, post, outGas⟩

/-- `take_successfulCallWithPostedWorldKeeps` with the native send charged at most `T` at its
`CALL` (`tariffAt`; `TakeTariffWithin`, nothing at `T = 36600`): an ether take needs
`1240 + 38389 - (36600 - T)`, forwards its transfer at least
`except64th (gas - (37901 - (36600 - T))) + 2300`, and returns with at most
`1240 + 34388 - (36600 - T)` and the transfer's spend used. -/
theorem take_successfulCallWithPostedWorldKeepsAt {f : Frame} {a : Address} {currency recipient amount : U256}
    {postWorld : World → Prop} {spend T : Nat}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code) (fork : WalkRules f.message.context.block.fork)
    (noValue : f.message.context.value = 0) (notStatic : f.message.context.isStatic = false)
    (packet : f.message.context.calldata = takePacket currency recipient amount)
    (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (unlocked : lockFlag f.checkpoint.world f.message.context ≠ 0)
    (positive : amount ≠ 0) (fits : amount.toNat < 2 ^ 127)
    (distinct : deltaSlotU256 f.message.context.caller.toU256 currency ≠ countSlotU256)
    (credit : ((f.checkpoint.world.transientStorage.getD f.message.context.recipient .empty).get
      (deltaSlotU256 f.message.context.caller.toU256 currency)) = amount)
    (ordinary : currency ≠ 0 →
      getDelegatedCodeAddress (f.checkpoint.world.state.get currency.toAddress).code = none)
    (funds : currency = 0 → ¬ (f.checkpoint.world.state.get f.message.context.recipient).balance < amount)
    (depth : f.message.context.depthLeft ≠ 0)
    (tariffAt : currency = 0 → TakeTariffWithin f recipient.toAddress
      (takePostedWorld f.checkpoint.world f.message.context.recipient
        (deltaSlotU256 f.message.context.caller.toU256 currency)) T)
    (gas : 1240 + (if currency = 0 then 38389 - (36600 - T) else 8755) ≤ f.message.gas)
    (width : f.message.gas < 2 ^ 256)
    (success : ∀ running site child, enter f = .run running →
      Nonempty (Frame.Run.Prefix running site) →
      site.pc = (if currency = 0 then 0x3222 else 0x3341) →
      step site = .ok (.spawn child ⟨.call 0 (if currency = 0 then 0 else 32), false⟩
        (if currency = 0 then 0x3223 else 0x3342)) →
      child.checkpoint.world = takePostedWorld f.checkpoint.world f.message.context.recipient
        (deltaSlotU256 f.message.context.caller.toU256 currency) →
      (if currency = 0 then except64th (f.message.gas - (37901 - (36600 - T))) + 2300
        else except64th (f.message.gas - 3979)) ≤ child.message.gas →
      child.message.gas ≤ f.message.gas + (if currency = 0 then 2300 else 0) →
      child.message.context.depthLeft = f.message.context.depthLeft - 1 →
      child.message.context.isStatic = false →
      TakeSpawn f currency child.message →
      ∃ result : TakeTransferReturn child postWorld,
        child.message.gas ≤ result.gas + spend ∧
        (currency ≠ 0 →
          result.output.length < 2 ^ 256 ∧
            (result.output.length = 0 ∨ 32 ≤ result.output.length ∧
              Bytes.toU256 (result.output.take 32) = 1))) :
    ∃ running out meter sub trail, enter f = .run running ∧
      RunKeeps running (.ok (.finished [] out)) (CallView.CallsAre · [fun made inside =>
        TakeTransferCall f.message.context currency recipient amount
          (takePostedWorld f.checkpoint.world f.message.context.recipient
            (deltaSlotU256 f.message.context.caller.toU256 currency)) made inside ∧
        TakeTransferBoundsAt f.message.context currency f.message.gas 1240 T made]) ∧
      settle f (.finished [] out) = .ok (.success [] out.machine.gasLeft meter out.world sub trail) ∧
      postWorld out.world ∧
      f.message.gas - (if currency = 0 then 1240 + 34388 - (36600 - T) else 4073) - spend ≤ out.machine.gasLeft := by
  obtain ⟨running, entered, posted⟩ := take_callPosted kind callee notPrecompile hc fork
    noValue notStatic packet canonicalCurrency canonicalRecipient unlocked positive fits distinct credit (by
      split at gas <;> omega)
  obtain ⟨⟨pc, actual, state⟩, ⟨posting⟩, atTransfer, sameContext, memory, size, pointer, ready⟩ := posted
  change pc = 0x31f8 at atTransfer
  change actual = f.message.context at sameContext
  subst pc
  subst actual
  have complete : ∃ out, RunKeeps ⟨0x31f8, f.message.context, state⟩ (.ok (.finished [] out))
        (CallView.CallsAre · [fun made inside =>
          TakeTransferCall f.message.context currency recipient amount
          (takePostedWorld f.checkpoint.world f.message.context.recipient
            (deltaSlotU256 f.message.context.caller.toU256 currency)) made inside ∧
          TakeTransferBoundsAt f.message.context currency f.message.gas 1240 T made]) ∧ postWorld out.world ∧
        f.message.gas - (if currency = 0 then 1240 + 34388 - (36600 - T) else 4073) - spend ≤ out.machine.gasLeft := by
    let postedWorld := takePostedWorld f.checkpoint.world f.message.context.recipient
      (deltaSlotU256 f.message.context.caller.toU256 currency)
    have sameState : postedWorld.state = f.checkpoint.world.state := by
      simp only [postedWorld, takePostedWorld, tstoreWorld]
    have remaining := gas
    by_cases native : currency = 0
    · rw [ite_eq_left native] at remaining ⊢
      have nativeReady : Sh postedWorld state [0, recipient, amount, 0x0e2f, 0x0b0d9c09]
          memory f.message.gas 1240 := ready.stack_eq (by rw [native])
      have nativeFunds : ¬ (postedWorld.state.get f.message.context.recipient).balance < amount := by
        rw [sameState]
        exact funds native
      rw [show TakeTransferCall f.message.context currency = TakeTransferCall f.message.context 0
        from by rw [native], show TakeTransferBoundsAt f.message.context currency =
        TakeTransferBoundsAt f.message.context 0 from by rw [native]]
      refine take_nativeTransferRunKeepsAt (postWorld := postWorld) (W := postedWorld) (S := [0x0b0d9c09])
        (spend := spend) (T := T) hc fork nativeReady notStatic positive depth nativeFunds
        (fun below r ⟨path⟩ atCall world => tariffAt native below running r entered
          ⟨Frame.Run.append posting path⟩ atCall world)
        (by omega) width (by simp only [List.length_cons, List.length_nil]; decide) ?_
      intro site child ⟨beforeCall⟩ atCall stepEq checkpointWorld gasFloor gasUpper childDepth childStatic
        message
      obtain ⟨result, spendCap, _⟩ := success running site child entered
        ⟨Frame.Run.append posting beforeCall⟩
        (by simpa only [native, ↓reduceIte] using atCall)
        (by simpa only [native, ↓reduceIte] using stepEq)
        checkpointWorld
        (by simpa only [native, ↓reduceIte, show 1240 + 36661 = 37901 from rfl] using gasFloor)
        (by simpa only [native, ↓reduceIte] using gasUpper)
        childDepth childStatic ⟨recipient, amount, packet, native ▸ message⟩
      exact ⟨result, spendCap⟩
    · rw [ite_eq_right native] at remaining ⊢
      have tokenOrdinary :
          getDelegatedCodeAddress (postedWorld.state.get currency.toAddress).code = none := by
        rw [sameState]
        exact ordinary native
      refine (fun ⟨out, keeps, post, outGas⟩ => ⟨out, keeps.mono fun _ hL => CallView.CallsAre.mono
        (.cons (fun _ _ h => ⟨h.1, TakeTransferBoundsAt.of_token h.2 native⟩) .nil) hL, post, outGas⟩)
        (take_erc20TransferRunKeeps (postWorld := postWorld) (W := postedWorld) (S := [0x0b0d9c09])
        (spend := spend) hc fork ready notStatic native canonicalCurrency canonicalRecipient size
        pointer depth tokenOrdinary remaining width
        (by simp only [List.length_cons, List.length_nil]; decide) ?_)
      intro site child ⟨beforeCall⟩ atCall stepEq checkpointWorld gasFloor gasUpper childDepth childStatic
        message
      obtain ⟨result, spendCap, accepted⟩ := success running site child entered
        ⟨Frame.Run.append posting beforeCall⟩
        (by simpa only [native, ↓reduceIte] using atCall)
        (by simpa only [native, ↓reduceIte] using stepEq)
        checkpointWorld
        (by simpa only [native, ↓reduceIte] using gasFloor)
        (by simpa only [native, ↓reduceIte, Nat.add_zero] using gasUpper)
        childDepth childStatic ⟨recipient, amount, packet, message⟩
      exact ⟨result, spendCap, accepted native⟩
  obtain ⟨out, suffix, post, outGas⟩ := complete
  let touched := out.recordTouch f.message.context.block.rules true f.message.context.recipient
  refine ⟨running, out, touched.machine.stateGas, touched.substate, touched.trail, entered,
    RunKeeps.prefix posting suffix, ?_, post, outGas⟩
  rw [MessageExecution.settle_ok_call f [] out kind]; rfl

/-- **The take's run, keeping its one call**: `take_successfulCallWithPostedWorld`, and the take
frame's calls at its own level are exactly the transfer (`TakeTransferCall`), made in the take's
context on the world with the take's debit and count posted, whose item is that of the nested
frame the take spawned. -/
theorem take_successfulCallWithPostedWorldKeeps {f : Frame} {a : Address} {currency recipient amount : U256}
    {postWorld : World → Prop} {spend : Nat}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code) (fork : WalkRules f.message.context.block.fork)
    (noValue : f.message.context.value = 0) (notStatic : f.message.context.isStatic = false)
    (packet : f.message.context.calldata = takePacket currency recipient amount)
    (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (unlocked : lockFlag f.checkpoint.world f.message.context ≠ 0)
    (positive : amount ≠ 0) (fits : amount.toNat < 2 ^ 127)
    (distinct : deltaSlotU256 f.message.context.caller.toU256 currency ≠ countSlotU256)
    (credit : ((f.checkpoint.world.transientStorage.getD f.message.context.recipient .empty).get
      (deltaSlotU256 f.message.context.caller.toU256 currency)) = amount)
    (ordinary : currency ≠ 0 →
      getDelegatedCodeAddress (f.checkpoint.world.state.get currency.toAddress).code = none)
    (funds : currency = 0 → ¬ (f.checkpoint.world.state.get f.message.context.recipient).balance < amount)
    (depth : f.message.context.depthLeft ≠ 0)
    (gas : 1240 + (if currency = 0 then 38389 else 8755) ≤ f.message.gas)
    (width : f.message.gas < 2 ^ 256)
    (success : ∀ running site child, enter f = .run running →
      Nonempty (Frame.Run.Prefix running site) →
      site.pc = (if currency = 0 then 0x3222 else 0x3341) →
      step site = .ok (.spawn child ⟨.call 0 (if currency = 0 then 0 else 32), false⟩
        (if currency = 0 then 0x3223 else 0x3342)) →
      child.checkpoint.world = takePostedWorld f.checkpoint.world f.message.context.recipient
        (deltaSlotU256 f.message.context.caller.toU256 currency) →
      (if currency = 0 then except64th (f.message.gas - 37901) + 2300
        else except64th (f.message.gas - 3979)) ≤ child.message.gas →
      child.message.gas ≤ f.message.gas + (if currency = 0 then 2300 else 0) →
      child.message.context.depthLeft = f.message.context.depthLeft - 1 →
      child.message.context.isStatic = false →
      TakeSpawn f currency child.message →
      ∃ result : TakeTransferReturn child postWorld,
        child.message.gas ≤ result.gas + spend ∧
        (currency ≠ 0 →
          result.output.length < 2 ^ 256 ∧
            (result.output.length = 0 ∨ 32 ≤ result.output.length ∧
              Bytes.toU256 (result.output.take 32) = 1))) :
    ∃ running out meter sub trail, enter f = .run running ∧
      RunKeeps running (.ok (.finished [] out)) (CallView.CallsAre · [fun made inside =>
        TakeTransferCall f.message.context currency recipient amount
          (takePostedWorld f.checkpoint.world f.message.context.recipient
            (deltaSlotU256 f.message.context.caller.toU256 currency)) made inside ∧
        TakeTransferBounds f.message.context currency f.message.gas 1240 made]) ∧
      settle f (.finished [] out) = .ok (.success [] out.machine.gasLeft meter out.world sub trail) ∧
      postWorld out.world ∧
      f.message.gas - (if currency = 0 then 35628 else 4073) - spend ≤ out.machine.gasLeft := by
  obtain ⟨running, out, meter, sub, trail, entered, keeps, settled, post, outGas⟩ :=
    take_successfulCallWithPostedWorldKeepsAt (T := 36600) kind callee notPrecompile hc fork noValue
      notStatic packet canonicalCurrency canonicalRecipient unlocked positive fits distinct credit
      ordinary funds depth (fun _ => TakeTariffWithin.worst _ _ _) gas width success
  refine ⟨running, out, meter, sub, trail, entered,
    keeps.mono fun _ hL => CallView.CallsAre.mono (.cons (fun _ _ h => ⟨h.1, h.2.weaken⟩) .nil) hL,
    settled, post, ?_⟩
  by_cases native : currency = 0
  · rw [ite_eq_left native] at outGas ⊢
    exact outGas
  · rw [ite_eq_right native] at outGas ⊢
    exact outGas

/-- **The take's transfer item.** The take frame `f` enters a run `running`, and some run `t` of it
to a finish makes exactly one call at its own level: the item `.call made inside after`, which is
the take's transfer (`TakeTransferCall`): made in `f`'s context, a plain call from the manager to
the recipient (native currency, carrying `amount`, no input) or to the token (no value,
`transfer(recipient, amount)`), the item of the nested frame `nested` spawned at the transfer site
(its message, its checkpoint world the take's posted world), so `made.start` is the world the
nested frame starts in, `made.result` its settled result, and `inside` exactly what the nested
frame's code tried (`CallItemOf`; empty when its code did not run). -/
theorem take_transferItem {f : Frame} {a : Address} {currency recipient amount : U256}
    {postWorld : World → Prop} {spend : Nat}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code) (fork : WalkRules f.message.context.block.fork)
    (noValue : f.message.context.value = 0) (notStatic : f.message.context.isStatic = false)
    (packet : f.message.context.calldata = takePacket currency recipient amount)
    (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (unlocked : lockFlag f.checkpoint.world f.message.context ≠ 0)
    (positive : amount ≠ 0) (fits : amount.toNat < 2 ^ 127)
    (distinct : deltaSlotU256 f.message.context.caller.toU256 currency ≠ countSlotU256)
    (credit : ((f.checkpoint.world.transientStorage.getD f.message.context.recipient .empty).get
      (deltaSlotU256 f.message.context.caller.toU256 currency)) = amount)
    (ordinary : currency ≠ 0 →
      getDelegatedCodeAddress (f.checkpoint.world.state.get currency.toAddress).code = none)
    (funds : currency = 0 → ¬ (f.checkpoint.world.state.get f.message.context.recipient).balance < amount)
    (depth : f.message.context.depthLeft ≠ 0)
    (gas : 1240 + (if currency = 0 then 38389 else 8755) ≤ f.message.gas)
    (width : f.message.gas < 2 ^ 256)
    (success : ∀ running site child, enter f = .run running →
      Nonempty (Frame.Run.Prefix running site) →
      site.pc = (if currency = 0 then 0x3222 else 0x3341) →
      step site = .ok (.spawn child ⟨.call 0 (if currency = 0 then 0 else 32), false⟩
        (if currency = 0 then 0x3223 else 0x3342)) →
      child.checkpoint.world = takePostedWorld f.checkpoint.world f.message.context.recipient
        (deltaSlotU256 f.message.context.caller.toU256 currency) →
      (if currency = 0 then except64th (f.message.gas - 37901) + 2300
        else except64th (f.message.gas - 3979)) ≤ child.message.gas →
      child.message.gas ≤ f.message.gas + (if currency = 0 then 2300 else 0) →
      child.message.context.depthLeft = f.message.context.depthLeft - 1 →
      child.message.context.isStatic = false →
      ∃ result : TakeTransferReturn child postWorld,
        child.message.gas ≤ result.gas + spend ∧
        (currency ≠ 0 →
          result.output.length < 2 ^ 256 ∧
            (result.output.length = 0 ∨ 32 ≤ result.output.length ∧
              Bytes.toU256 (result.output.take 32) = 1))) :
    ∃ running out, enter f = .run running ∧
      ∃ t : Frame.Run running (.exit (.ok (.finished [] out))), ∃ made inside after,
        CallView.calls (CallView.tried t) = [.call made inside after] ∧
        TakeTransferCall f.message.context currency recipient amount
          (takePostedWorld f.checkpoint.world f.message.context.recipient
            (deltaSlotU256 f.message.context.caller.toU256 currency)) made inside ∧
        postWorld out.world := by
  obtain ⟨running, out, _, _, _, entered, keeps, _, post, _⟩ :=
    take_successfulCallWithPostedWorldKeeps kind callee notPrecompile hc fork noValue notStatic packet
      canonicalCurrency canonicalRecipient unlocked positive fits distinct credit ordinary funds depth
      gas width fun running site child entered path atCall spawned world gasFloor gasUpper childDepth
        childStatic _ => success running site child entered path atCall spawned world gasFloor gasUpper
          childDepth childStatic
  obtain ⟨t, made, inside, after, calls, item⟩ := keeps.single
  exact ⟨running, out, entered, t, made, inside, after, calls, item.1, post⟩

/-- A fresh take runs to settlement and gives the actual nested transfer's
checkpoint world, forwarded gas floor, depth, and staticity after the take's
debit and count update. -/
theorem take_successfulCallWithPostedWorld {f : Frame} {a : Address} {currency recipient amount : U256}
    {postWorld : World → Prop} {spend : Nat}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code) (fork : WalkRules f.message.context.block.fork)
    (noValue : f.message.context.value = 0) (notStatic : f.message.context.isStatic = false)
    (packet : f.message.context.calldata = takePacket currency recipient amount)
    (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (unlocked : lockFlag f.checkpoint.world f.message.context ≠ 0)
    (positive : amount ≠ 0) (fits : amount.toNat < 2 ^ 127)
    (distinct : deltaSlotU256 f.message.context.caller.toU256 currency ≠ countSlotU256)
    (credit : ((f.checkpoint.world.transientStorage.getD f.message.context.recipient .empty).get
      (deltaSlotU256 f.message.context.caller.toU256 currency)) = amount)
    (ordinary : currency ≠ 0 →
      getDelegatedCodeAddress (f.checkpoint.world.state.get currency.toAddress).code = none)
    (funds : currency = 0 → ¬ (f.checkpoint.world.state.get f.message.context.recipient).balance < amount)
    (depth : f.message.context.depthLeft ≠ 0)
    (gas : 1240 + (if currency = 0 then 38389 else 8755) ≤ f.message.gas)
    (width : f.message.gas < 2 ^ 256)
    (success : ∀ running site child, enter f = .run running →
      Nonempty (Frame.Run.Prefix running site) →
      site.pc = (if currency = 0 then 0x3222 else 0x3341) →
      step site = .ok (.spawn child ⟨.call 0 (if currency = 0 then 0 else 32), false⟩
        (if currency = 0 then 0x3223 else 0x3342)) →
      child.checkpoint.world = takePostedWorld f.checkpoint.world f.message.context.recipient
        (deltaSlotU256 f.message.context.caller.toU256 currency) →
      (if currency = 0 then except64th (f.message.gas - 37901) + 2300
        else except64th (f.message.gas - 3979)) ≤ child.message.gas →
      child.message.gas ≤ f.message.gas + (if currency = 0 then 2300 else 0) →
      child.message.context.depthLeft = f.message.context.depthLeft - 1 →
      child.message.context.isStatic = false →
      ∃ result : TakeTransferReturn child postWorld,
        child.message.gas ≤ result.gas + spend ∧
        (currency ≠ 0 →
          result.output.length < 2 ^ 256 ∧
            (result.output.length = 0 ∨ 32 ≤ result.output.length ∧
              Bytes.toU256 (result.output.take 32) = 1))) :
    ∃ running out meter sub trail, enter f = .run running ∧
      Nonempty (Frame.Run running (.exit (.ok (.finished [] out)))) ∧
      settle f (.finished [] out) = .ok (.success [] out.machine.gasLeft meter out.world sub trail) ∧
      postWorld out.world ∧
      f.message.gas - (if currency = 0 then 35628 else 4073) - spend ≤ out.machine.gasLeft :=
  let ⟨running, out, meter, sub, trail, entered, keeps, settled, post, outGas⟩ :=
    take_successfulCallWithPostedWorldKeeps kind callee notPrecompile hc fork noValue notStatic packet
      canonicalCurrency canonicalRecipient unlocked positive fits distinct credit ordinary funds depth
      gas width fun running site child entered path atCall spawned world gasFloor gasUpper childDepth
        childStatic _ => success running site child entered path atCall spawned world gasFloor gasUpper
          childDepth childStatic
  ⟨running, out, meter, sub, trail, entered, keeps.nonempty, settled, post, outGas⟩

/-- A fresh PoolManager take runs to settlement when its actual external
transfer returns successfully with a result accepted by the selected arm. -/
theorem take_successfulCall {f : Frame} {a : Address} {currency recipient amount : U256}
    {postWorld : World → Prop}
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code) (fork : WalkRules f.message.context.block.fork)
    (noValue : f.message.context.value = 0) (notStatic : f.message.context.isStatic = false)
    (packet : f.message.context.calldata = takePacket currency recipient amount)
    (canonicalCurrency : U256.and currency mask160 = currency)
    (canonicalRecipient : U256.and recipient mask160 = recipient)
    (unlocked : lockFlag f.checkpoint.world f.message.context ≠ 0)
    (positive : amount ≠ 0) (fits : amount.toNat < 2 ^ 127)
    (distinct : deltaSlotU256 f.message.context.caller.toU256 currency ≠ countSlotU256)
    (credit : ((f.checkpoint.world.transientStorage.getD f.message.context.recipient .empty).get
      (deltaSlotU256 f.message.context.caller.toU256 currency)) = amount)
    (ordinary : currency ≠ 0 →
      getDelegatedCodeAddress (f.checkpoint.world.state.get currency.toAddress).code = none)
    (funds : currency = 0 → ¬ (f.checkpoint.world.state.get f.message.context.recipient).balance < amount)
    (depth : f.message.context.depthLeft ≠ 0)
    (gas : 1240 + (if currency = 0 then 38389 else 8755) ≤ f.message.gas)
    (width : f.message.gas < 2 ^ 256)
    (success : ∀ running site child, enter f = .run running →
      Nonempty (Frame.Run.Prefix running site) →
      site.pc = (if currency = 0 then 0x3222 else 0x3341) →
      step site = .ok (.spawn child ⟨.call 0 (if currency = 0 then 0 else 32), false⟩
        (if currency = 0 then 0x3223 else 0x3342)) →
      ∃ result : TakeTransferReturn child postWorld, currency ≠ 0 →
        result.output.length < 2 ^ 256 ∧
          (result.output.length = 0 ∨ 32 ≤ result.output.length ∧
            Bytes.toU256 (result.output.take 32) = 1)) :
    ∃ running out meter sub trail, enter f = .run running ∧
      Nonempty (Frame.Run running (.exit (.ok (.finished [] out)))) ∧
      settle f (.finished [] out) = .ok (.success [] out.machine.gasLeft meter out.world sub trail) ∧
      postWorld out.world := by
  obtain ⟨running, out, meter, sub, trail, entered, run, settled, post, _⟩ :=
    take_successfulCallWithPostedWorld (spend := f.message.gas + 2300) kind callee notPrecompile
      hc fork noValue notStatic packet canonicalCurrency canonicalRecipient unlocked positive fits
      distinct credit ordinary funds depth gas width
      (fun running site child entered walk atCall spawned _ _ gasUpper _ _ => by
        obtain ⟨result, accepted⟩ := success running site child entered walk atCall spawned
        refine ⟨result, ?_, accepted⟩
        by_cases h0 : currency = 0
        · rw [ite_eq_left h0] at gasUpper
          exact gasUpper.trans (Nat.le_add_left _ _)
        · rw [ite_eq_right h0] at gasUpper
          exact gasUpper.trans ((Nat.add_le_add_left (Nat.zero_le 2300) _).trans (Nat.le_add_left _ _)))
  exact ⟨running, out, meter, sub, trail, entered, run, settled, post⟩

private theorem exttload_dispatchRows0 {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s [0xf135baaa] m G 84) (gas : 194 ≤ G)
    (k : ∀ t, Sh W t [0xf135baaa] m G 194 → Reach ⟨0x5b, ctx, t⟩ P) :
    Reach ⟨0x24, ctx, s⟩ P := by
  refine selectorProbe_miss (pc := 0x24) (a := 0x01) (b := 0xff) (c := 0xc9) (d := 0xa7) (e := 0x2c) (f := 0x16)
    (by decide +kernel) hc (by decide +kernel) h (by omega) fun _ h1 => ?_
  refine selectorProbe_miss (pc := 0x2f) (a := 0x09) (b := 0x5b) (c := 0xcd) (d := 0xb6) (e := 0x2b) (f := 0x6c)
    (by decide +kernel) hc (by decide +kernel) h1 (by omega) fun _ h2 => ?_
  refine selectorProbe_miss (pc := 0x3a) (a := 0x0b) (b := 0x0d) (c := 0x9c) (d := 0x09) (e := 0x2a) (f := 0xe0)
    (by decide +kernel) hc (by decide +kernel) h2 (by omega) fun _ h3 => ?_
  refine selectorProbe_miss (pc := 0x45) (a := 0x11) (b := 0xda) (c := 0x60) (d := 0xb4) (e := 0x2a) (f := 0x85)
    (by decide +kernel) hc (by decide +kernel) h3 (by omega) fun _ h4 => ?_
  exact selectorProbe_miss (pc := 0x50) (a := 0x15) (b := 0x6e) (c := 0x29) (d := 0xf6) (e := 0x29) (f := 0xd5)
    (by decide +kernel) hc (by decide +kernel) h4 (by omega) k

private theorem exttload_dispatchRows5 {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s [0xf135baaa] m G 194) (gas : 304 ≤ G)
    (k : ∀ t, Sh W t [0xf135baaa] m G 304 → Reach ⟨0x92, ctx, t⟩ P) :
    Reach ⟨0x5b, ctx, s⟩ P := by
  refine selectorProbe_miss (pc := 0x5b) (a := 0x1e) (b := 0x2e) (c := 0xae) (d := 0xaf) (e := 0x29) (f := 0x9b)
    (by decide +kernel) hc (by decide +kernel) h (by omega) fun _ h6 => ?_
  refine selectorProbe_miss (pc := 0x66) (a := 0x23) (b := 0x42) (c := 0x66) (d := 0xd7) (e := 0x26) (f := 0xfc)
    (by decide +kernel) hc (by decide +kernel) h6 (by omega) fun _ h7 => ?_
  refine selectorProbe_miss (pc := 0x71) (a := 0x2d) (b := 0x77) (c := 0x13) (d := 0x89) (e := 0x26) (f := 0x51)
    (by decide +kernel) hc (by decide +kernel) h7 (by omega) fun _ h8 => ?_
  refine selectorProbe_miss (pc := 0x7c) (a := 0x35) (b := 0xfd) (c := 0x63) (d := 0x1a) (e := 0x25) (f := 0xdd)
    (by decide +kernel) hc (by decide +kernel) h8 (by omega) fun _ h9 => ?_
  exact selectorProbe_miss (pc := 0x87) (a := 0x3d) (b := 0xd4) (c := 0x5a) (d := 0xdb) (e := 0x25) (f := 0x79)
    (by decide +kernel) hc (by decide +kernel) h9 (by omega) k

private theorem exttload_dispatchRows10 {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s [0xf135baaa] m G 304) (gas : 414 ≤ G)
    (k : ∀ t, Sh W t [0xf135baaa] m G 414 → Reach ⟨0xc9, ctx, t⟩ P) :
    Reach ⟨0x92, ctx, s⟩ P := by
  refine selectorProbe_miss (pc := 0x92) (a := 0x42) (b := 0x6a) (c := 0x84) (d := 0x93) (e := 0x24) (f := 0xf5)
    (by decide +kernel) hc (by decide +kernel) h (by omega) fun _ h11 => ?_
  refine selectorProbe_miss (pc := 0x9d) (a := 0x48) (b := 0xc8) (c := 0x94) (d := 0x91) (e := 0x22) (f := 0x6a)
    (by decide +kernel) hc (by decide +kernel) h11 (by omega) fun _ h12 => ?_
  refine selectorProbe_miss (pc := 0xa8) (a := 0x52) (b := 0x75) (c := 0x96) (d := 0x51) (e := 0x21) (f := 0x52)
    (by decide +kernel) hc (by decide +kernel) h12 (by omega) fun _ h13 => ?_
  refine selectorProbe_miss (pc := 0xb3) (a := 0x55) (b := 0x8a) (c := 0x72) (d := 0x97) (e := 0x20) (f := 0x7b)
    (by decide +kernel) hc (by decide +kernel) h13 (by omega) fun _ h14 => ?_
  exact selectorProbe_miss (pc := 0xbe) (a := 0x59) (b := 0x8a) (c := 0xf9) (d := 0xe7) (e := 0x1f) (f := 0xe3)
    (by decide +kernel) hc (by decide +kernel) h14 (by omega) k

private theorem exttload_dispatchRows15 {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s [0xf135baaa] m G 414) (gas : 524 ≤ G)
    (k : ∀ t, Sh W t [0xf135baaa] m G 524 → Reach ⟨0x100, ctx, t⟩ P) :
    Reach ⟨0xc9, ctx, s⟩ P := by
  refine selectorProbe_miss (pc := 0xc9) (a := 0x5a) (b := 0x6b) (c := 0xcf) (d := 0xda) (e := 0x14) (f := 0x4f)
    (by decide +kernel) hc (by decide +kernel) h (by omega) fun _ h16 => ?_
  refine selectorProbe_miss (pc := 0xd4) (a := 0x62) (b := 0x76) (c := 0xcb) (d := 0xbe) (e := 0x0f) (f := 0x96)
    (by decide +kernel) hc (by decide +kernel) h16 (by omega) fun _ h17 => ?_
  refine selectorProbe_miss (pc := 0xdf) (a := 0x7e) (b := 0x87) (c := 0xce) (d := 0x7d) (e := 0x0e) (f := 0x59)
    (by decide +kernel) hc (by decide +kernel) h17 (by omega) fun _ h18 => ?_
  refine selectorProbe_miss (pc := 0xea) (a := 0x80) (b := 0xf0) (c := 0xb4) (d := 0x4c) (e := 0x0d) (f := 0x87)
    (by decide +kernel) hc (by decide +kernel) h18 (by omega) fun _ h19 => ?_
  exact selectorProbe_miss (pc := 0xf5) (a := 0x81) (b := 0x61) (c := 0xb8) (d := 0x74) (e := 0x0c) (f := 0x31)
    (by decide +kernel) hc (by decide +kernel) h19 (by omega) k

private theorem exttload_dispatchRows20 {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s [0xf135baaa] m G 524) (gas : 634 ≤ G)
    (k : ∀ t, Sh W t [0xf135baaa] m G 634 → Reach ⟨0x137, ctx, t⟩ P) :
    Reach ⟨0x100, ctx, s⟩ P := by
  refine selectorProbe_miss (pc := 0x100) (a := 0x8d) (b := 0xa5) (c := 0xcb) (d := 0x5b) (e := 0x0b) (f := 0xe1)
    (by decide +kernel) hc (by decide +kernel) h (by omega) fun _ h21 => ?_
  refine selectorProbe_miss (pc := 0x10b) (a := 0x97) (b := 0xe8) (c := 0xcd) (d := 0x4e) (e := 0x0b) (f := 0x7e)
    (by decide +kernel) hc (by decide +kernel) h21 (by omega) fun _ h22 => ?_
  refine selectorProbe_miss (pc := 0x116) (a := 0x9b) (b := 0xf6) (c := 0x64) (d := 0x5f) (e := 0x0b) (f := 0x31)
    (by decide +kernel) hc (by decide +kernel) h22 (by omega) fun _ h23 => ?_
  refine selectorProbe_miss (pc := 0x121) (a := 0xa5) (b := 0x84) (c := 0x11) (d := 0x94) (e := 0x0a) (f := 0x66)
    (by decide +kernel) hc (by decide +kernel) h23 (by omega) fun _ h24 => ?_
  exact selectorProbe_miss (pc := 0x12c) (a := 0xb6) (b := 0x36) (c := 0x3c) (d := 0xf2) (e := 0x09) (f := 0xd5)
    (by decide +kernel) hc (by decide +kernel) h24 (by omega) k

private theorem exttload_dispatchRows25 {ctx : CallContext} {s : Frame.State} {W : World}
    {m : Memory} {G : Nat} {P : Frame.Running → Prop}
    (hc : ctx.code = code) (h : Sh W s [0xf135baaa] m G 634) (gas : 700 ≤ G)
    (k : ∀ t, Sh W t [0xf135baaa] m G 700 → Reach ⟨0x8f4, ctx, t⟩ P) :
    Reach ⟨0x137, ctx, s⟩ P := by
  refine selectorProbe_miss (pc := 0x137) (a := 0xdb) (b := 0xd0) (c := 0x35) (d := 0xff) (e := 0x09) (f := 0x7f)
    (by decide +kernel) hc (by decide +kernel) h (by omega) fun _ h26 => ?_
  refine selectorProbe_miss (pc := 0x142) (a := 0xf0) (b := 0x2d) (c := 0xe3) (d := 0xb2) (e := 0x09) (f := 0x2e)
    (by decide +kernel) hc (by decide +kernel) h26 (by omega) fun _ h27 => ?_
  exact selectorProbe_hit (pc := 0x14d) (a := 0xf1) (b := 0x35) (c := 0xba) (d := 0xaa) (e := 0x08) (f := 0xf4)
    (by decide +kernel) hc (by decide +kernel) h27 (by omega) k

/-- A fresh frame on the deployed lookup packet reaches the getter branch
with the selector on the stack, the prologue memory and 700 gas spent. -/
theorem exttload_dispatch {ctx : CallContext} {s : Frame.State} {W : World}
    {G : Nat} {key : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (packet : ctx.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    (initial : Sh W s [] Memory.empty G 0) (gas : 700 ≤ G) :
    Reach ⟨0, ctx, s⟩ fun r =>
      r.pc = 0x08f4 ∧ r.context = ctx ∧ Sh W r.state [0xf135baaa] mem0 G 700 := by
  refine exttload_dispatchPrefix hc fork packet initial (by omega) fun _ h0 => ?_
  refine exttload_dispatchRows0 hc h0 (by omega) fun _ h5 => ?_
  refine exttload_dispatchRows5 hc h5 (by omega) fun _ h10 => ?_
  refine exttload_dispatchRows10 hc h10 (by omega) fun _ h15 => ?_
  refine exttload_dispatchRows15 hc h15 (by omega) fun _ h20 => ?_
  refine exttload_dispatchRows20 hc h20 (by omega) fun _ h25 => ?_
  exact exttload_dispatchRows25 hc h25 gas fun _ h28 => Reach.here ⟨rfl, rfl, h28⟩

/-- At the deployed `exttload(bytes32)` branch, the one-word lookup returns the
recipient's transient word at the supplied key. The prologue has paid for 96
bytes of memory, so this body spends 159 gas and preserves the world. -/
theorem exttload_bodyKeeps {ctx : CallContext} {s : Frame.State} {W : World} {S : List U256}
    {m : Memory} {G : Nat} {key : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (noValue : ctx.value = 0) (packet : ctx.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    (initial : Sh W s S m G 0) (memSize : m.size = 96)
    (gas : 159 ≤ G) (room : S.length + 3 < 1024) :
    ∃ out, RunKeeps ⟨0x08f4, ctx, s⟩
      (.ok (.finished ((W.transientStorage.getD ctx.recipient .empty).get key).toBytes out)) (CallView.CallsAre · []) ∧
      out.world = W ∧ out.machine.gasLeft = G - 159 := by
  let value : U256 := (W.transientStorage.getD ctx.recipient .empty).get key
  let written := m.write 0 value.toBytes
  let minusFour : U256 := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc
  have enabled := (forks_opcodes _ fork).1
  have transient := (forks_access _ fork).1
  have packetSize : ctx.calldata.length.toU256 = (0x24 : U256) := by
    rw [packet, List.length_append, U256.length_toBytes]
    rfl
  have savedKey : Bytes.toU256 (ctx.calldata.sliceD (0x04 : U256).toNat 32 0) = key := by
    have rest : ([0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes).drop 4 = key.toBytes := by
      rw [List.drop_append_of_le_length (by decide)]
      rfl
    rw [packet, show (0x04 : U256).toNat = 4 from rfl, List.sliceD, rest,
      List.takeD_eq_self 0 (U256.length_toBytes _).symm, U256.toU256_toBytes]
  have writtenSize : written.size = 96 :=
    (size_mstore memSize (by decide) 0 value).trans (by decide)
  have walk : Reach ⟨0x08f4, ctx, s⟩ fun r =>
      r.pc = 0x092d ∧ r.context = ctx ∧ Sh W r.state (0 :: 32 :: S) written G 159 := by
    refine initial.jumpdest hc (pc := 0x08f4) (jumpAt_trie (by decide +kernel))
      (by omega) 1 rfl fun _ h1 => ?_
    refine h1.callvalue hc (pc := 0x08f5) (nextAt_trie (by decide +kernel))
      (by omega) (by omega) 3 rfl fun _ h3 => ?_
    refine (h3.top_eq noValue).push hc (pc := 0x08f6) [0x03, 0x30] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega)
      (by simp only [List.length_cons]; omega) 0x0330 6 rfl rfl fun _ h6 => ?_
    refine h6.jumpi_fall hc (pc := 0x08f9) (jumpAt_trie (by decide +kernel))
      (by omega) 16 rfl fun _ h16 => ?_
    refine h16.push hc (pc := 0x08fa) [0x20] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by omega)
      0x20 19 rfl rfl fun _ h19 => ?_
    refine h19.push hc (pc := 0x08fc) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
      0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xfc] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega)
      (by simp only [List.length_cons]; omega) minusFour 22 (by decide +kernel) rfl fun _ h22 => ?_
    refine h22.calldatasize hc (pc := 0x091d) (nextAt_trie (by decide +kernel))
      (by omega) (by simp only [List.length_cons]; omega) 24 rfl fun _ h24 => ?_
    refine (h24.top_eq packetSize).bin hc (pc := 0x091e) (op := .add) rfl
      (nextAt_trie (by decide +kernel)) (by omega) (by simp only [List.length_cons]; omega)
      0x20 (by decide +kernel) 27 rfl fun _ h27 => ?_
    refine h27.bin hc (pc := 0x091f) (op := .slt) rfl (nextAt_trie (by decide +kernel))
      (by omega) (by omega) 0 (by decide +kernel) 30 rfl fun _ h30 => ?_
    refine h30.push hc (pc := 0x0920) [0x03, 0x30] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega)
      (by simp only [List.length_cons]; omega) 0x0330 33 rfl rfl fun _ h33 => ?_
    refine h33.jumpi_fall hc (pc := 0x0923) (jumpAt_trie (by decide +kernel))
      (by omega) 43 rfl fun _ h43 => ?_
    refine h43.push hc (pc := 0x0924) [0x04] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by omega)
      0x04 46 rfl rfl fun _ h46 => ?_
    refine h46.calldataload hc (pc := 0x0926) (nextAt_trie (by decide +kernel))
      (by omega) (by omega) 49 rfl fun _ h49 => ?_
    refine (h49.top_eq savedKey).tload hc (pc := 0x0927) (nextAt_trie (by decide +kernel))
      transient (by omega) (by omega) 149 rfl fun _ h149 => ?_
    refine h149.push0 hc (pc := 0x0928) (by decide) (nextAt_trie (by decide +kernel)) enabled
      (by omega) (by simp only [List.length_cons]; omega) 151 rfl fun _ h151 => ?_
    refine h151.mstore hc (pc := 0x0929) (nextAt_trie (by decide +kernel))
      (k := 3) (by rw [memSize]; decide) (by omega) 154 rfl fun _ h154 => ?_
    refine h154.push hc (pc := 0x092a) [0x20] (by decide)
      (nextAt_trie (by decide +kernel)) (by decide) (by omega) (by omega)
      0x20 157 rfl rfl fun _ h157 => ?_
    refine h157.push0 hc (pc := 0x092c) (by decide) (nextAt_trie (by decide +kernel)) enabled
      (by omega) (by simp only [List.length_cons]; omega) 159 rfl fun _ ready => ?_
    exact Reach.here ⟨rfl, rfl, ready⟩
  obtain ⟨⟨pc, actual, state⟩, ⟨path⟩, hpc, hctx, ready⟩ := walk
  change pc = 0x092d at hpc
  change actual = ctx at hctx
  subst pc
  subst actual
  let out := wordPost state S 0
  have decoded : HaltOp.At ctx.code 0x092d .return_ := by
    rw [HaltOp.At, hc, ← getOpT_eq codeTrie]
    rfl
  have inside : memorySizeAfterAccess state.machine.memory.size 0 32 = state.machine.memory.size := by
    rw [ready.memory, writtenSize]
    decide
  have ext : (state.machine.memory.read 0 32).2 = state.machine.memory :=
    Memory.extend_eq_self inside
  have readBytes : (state.machine.memory.read 0 32).1 = value.toBytes := by
    rw [ready.memory, ← U256.length_toBytes value]
    exact Memory.read_write_exact m 0 value.toBytes
  have noCharge : calculateMemoryGasCost
      (memorySizeAfterAccesses state.machine.memory.size [(0, 32)]) -
      calculateMemoryGasCost state.machine.memory.size = 0 := by
    simp only [memorySizeAfterAccesses, inside, Nat.sub_self]
  have halted : step ⟨0x092d, ctx, state⟩ = .ok (.exit (.finished value.toBytes out)) := by
    have stack : state.machine.stack = 0 :: 32 :: S := ready.stack
    have zeroNat : (0 : U256).toNat = 0 := rfl
    have thirtyTwoNat : (32 : U256).toNat = 32 := rfl
    rw [step_of_halt (r := ⟨0x092d, ctx, state⟩) decoded]
    simp only [HaltOp.step, Frame.Exit.catchHalt, Frame.State.popToNat, Frame.State.liftMachineValue,
      Frame.State.liftMachine, Frame.State.chargeGas, Machine.popToNat, Machine.pop, stack,
      Frame.State.withMachine, Machine.memoryExpansionCost, zeroNat, thirtyTwoNat, noCharge,
      Machine.chargeGas, safeSub, Nat.zero_le, Nat.sub_zero, bind, Except.bind, pure, Except.pure,
      Machine.readMemory, readBytes, ext, Except.map, wordPost, out, ↓reduceIte]
  refine ⟨out, RunKeeps.prefix path (RunKeeps.callFree (.halt halted) trivial), ready.world, ?_⟩
  exact (Nat.sub_zero _).trans ready.gas

theorem exttload_body {ctx : CallContext} {s : Frame.State} {W : World} {S : List U256}
    {m : Memory} {G : Nat} {key : U256}
    (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (noValue : ctx.value = 0) (packet : ctx.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    (initial : Sh W s S m G 0) (memSize : m.size = 96)
    (gas : 159 ≤ G) (room : S.length + 3 < 1024) :
    ∃ out, Nonempty (Frame.Run ⟨0x08f4, ctx, s⟩
      (.exit (.ok (.finished ((W.transientStorage.getD ctx.recipient .empty).get key).toBytes out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - 159 := by
  obtain ⟨out, run, rest⟩ :=
    exttload_bodyKeeps (ctx := ctx) (s := s) (W := W) (S := S) (m := m) (G := G) (key := key) hc fork
    noValue packet initial memSize gas room
  exact ⟨out, run.nonempty, rest⟩

/-- From fresh PoolManager frame entry, the deployed single-key query
returns the current recipient's transient word in exactly 859 gas. -/
theorem exttload_runKeeps {ctx : CallContext} {s : Frame.State} {W : World}
    {G : Nat} {key : U256} (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (noValue : ctx.value = 0) (packet : ctx.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    (initial : Sh W s [] Memory.empty G 0) (gas : 859 ≤ G) :
    ∃ out, RunKeeps ⟨0, ctx, s⟩
      (.ok (.finished ((W.transientStorage.getD ctx.recipient .empty).get key).toBytes out)) (CallView.CallsAre · []) ∧
      out.world = W ∧ out.machine.gasLeft = G - 859 := by
  obtain ⟨⟨pc, context, state⟩, ⟨path⟩, atLookup, sameContext, ready⟩ :=
    exttload_dispatch hc fork packet initial (by omega)
  change pc = 0x08f4 at atLookup
  change context = ctx at sameContext
  subst pc
  subst context
  have fromBranch := ready.regas (G' := G - 700) (c' := 0)
    (Nat.zero_le _) (Nat.sub_zero _).symm
  obtain ⟨out, body, world, left⟩ :=
    exttload_bodyKeeps hc fork noValue packet fromBranch (by decide +kernel) (by omega) (by decide)
  exact ⟨out, RunKeeps.prefix path body, world, left.trans (Nat.sub_sub _ _ _)⟩

theorem exttload_run {ctx : CallContext} {s : Frame.State} {W : World}
    {G : Nat} {key : U256} (hc : ctx.code = code) (fork : WalkRules ctx.block.fork)
    (noValue : ctx.value = 0) (packet : ctx.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    (initial : Sh W s [] Memory.empty G 0) (gas : 859 ≤ G) :
    ∃ out, Nonempty (Frame.Run ⟨0, ctx, s⟩
      (.exit (.ok (.finished ((W.transientStorage.getD ctx.recipient .empty).get key).toBytes out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - 859 := by
  obtain ⟨out, run, rest⟩ :=
    exttload_runKeeps (ctx := ctx) (s := s) (W := W) (G := G) (key := key) hc fork noValue packet initial
    gas
  exact ⟨out, run.nonempty, rest⟩

/-- The deployed lookup enters and settles a non-precompile call with its
32-byte result and exact remaining child gas. -/
theorem exttload_callKeeps {f : Frame} {a : Address} {key : U256}
    (kind : f.message.kind = .call)
    (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code)
    (fork : WalkRules f.message.context.block.fork)
    (noValue : f.message.context.value = 0)
    (packet : f.message.context.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    (gas : 859 ≤ f.message.gas) :
    let bytes := ((f.checkpoint.world.transientStorage.getD f.message.context.recipient .empty).get key).toBytes
    ∃ running out meter sub trail, enter f = .run running ∧
      RunKeeps running (.ok (.finished bytes out)) (CallView.CallsAre · []) ∧
      settle f (.finished bytes out) =
        .ok (.success bytes (f.message.gas - 859) meter f.checkpoint.world sub trail) := by
  obtain ⟨⟨pc, context, state⟩, entered, atEntry, sameContext, initial⟩ :=
    enter_call_fresh kind noValue callee notPrecompile
  change pc = 0 at atEntry
  change context = f.message.context at sameContext
  subst pc
  subst context
  obtain ⟨out, run, world, left⟩ := exttload_runKeeps hc fork noValue packet initial gas
  let bytes := ((f.checkpoint.world.transientStorage.getD f.message.context.recipient .empty).get key).toBytes
  let touched := out.recordTouch f.message.context.block.rules true f.message.context.recipient
  refine ⟨_, out, touched.machine.stateGas, touched.substate, touched.trail, entered, run, ?_⟩
  rw [MessageExecution.settle_ok_call f bytes out kind]
  change (Except.ok (.success bytes out.machine.gasLeft touched.machine.stateGas out.world
      touched.substate touched.trail) : Except Fault Frame.Result) = _
  rw [left, world]

theorem exttload_call {f : Frame} {a : Address} {key : U256}
    (kind : f.message.kind = .call)
    (callee : f.message.codeAddress = some a)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile a)
    (hc : f.message.context.code = code)
    (fork : WalkRules f.message.context.block.fork)
    (noValue : f.message.context.value = 0)
    (packet : f.message.context.calldata = [0xf1, 0x35, 0xba, 0xaa] ++ key.toBytes)
    (gas : 859 ≤ f.message.gas) :
    let bytes := ((f.checkpoint.world.transientStorage.getD f.message.context.recipient .empty).get key).toBytes
    ∃ running out meter sub trail, enter f = .run running ∧
      Nonempty (Frame.Run running (.exit (.ok (.finished bytes out)))) ∧
      settle f (.finished bytes out) =
        .ok (.success bytes (f.message.gas - 859) meter f.checkpoint.world sub trail) := by
  obtain ⟨running, out, meter, sub, trail, entered, run, settled⟩ :=
    exttload_callKeeps (f := f) (a := a) (key := key) kind callee notPrecompile hc fork noValue packet
    gas
  exact ⟨running, out, meter, sub, trail, entered, run.nonempty, settled⟩

end Blanc.Lift.UniswapV4.PoolManager.GasUnlock
