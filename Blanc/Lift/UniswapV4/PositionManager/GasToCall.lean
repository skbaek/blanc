import Blanc.Lift.UniswapV4.PositionManager.GasEntry
import Blanc.Lift.UniswapV4.PositionManager.CheckTrie
import Blanc.Lift.MemFacts

/-!
# W12, continued: the body of `modifyLiquidities` to its first `CALL`, with its gas

The deployed position manager from the body of `modifyLiquidities(bytes,uint256)` at pc `0x20c5`
(where `GasEntry.entry_exact` arrives, 880 gas spent) to the `CALL` of the manager's
`unlock(bytes)` at pc `0x21ba`: 136 more own steps, **exactly 778 more gas**, so `1658` from
pc `0` to the `CALL`; then the `CALL`'s own step, which opens the child with all but one
sixty-fourth of what is left after the account access.

What the walk assumes of the frame is `Req` (the code, a covered fork, the words the body reads of
the call data, a deadline not passed, a frame that is not static) and of the world `LockClear` (the
lock's transient word has its low 160 bits zero: the read at pc `0x211e`). Nothing here is a
premise about outside code: no step on this path reads return data, an account or storage.

Every own-code memory extension on the path is fixed by the call data's `bytes` length word
(`0x240`): three words at the prologue, two for the selector word at `0x80`, one each for the two
head words, eighteen for the copied bytes and one for the zero word after them, 26 words in all.
The `CALL`'s input window `0x80 … 0x304` and its empty output window extend nothing.

The per-step lines of the eight stretches were written from an independent Python trace of the
bytes (pc, opcode, stack and charge at each step); the kernel checks each decode, word and charge.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasToCall

open Jaune Blanc.Lift Blanc.Lift.UniswapV4.PositionManager.GasEntry

/-! ### What the walk reads of the frame and the world -/

/-- The lock's transient slot (`Locker.LOCKED_BY_SLOT`), the `PUSH32` operand at pc `0x20fd` (read
by the `TLOAD` at `0x211e`) and at pc `0x2125` (written by the `TSTORE` at `0x2146`). -/
def lockKey : U256 := 0x0aedd6bde10e3aa2adec092b02a3e3e805795516cda41f27aa145b8f300af87a

/-- The lock word the frame reads: the recipient's transient word at the lock's slot. -/
def lockWord (W : World) (ctx : CallContext) : U256 :=
  (W.transientStorage.getD ctx.recipient .empty).get lockKey

/-- **The lock is clear**, as the bytecode tests it at pc `0x211f`: the lock word's low 160 bits
are zero. -/
def LockClear (W : World) (ctx : CallContext) : Prop :=
  U256.and (lockWord W ctx) 0xffffffffffffffffffffffffffffffffffffffff = 0

/-- The world after the `TSTORE` at pc `0x2146`: the caller written into the lock. -/
def lockedWorld (W : World) (ctx : CallContext) : World :=
  tstoreWorld W ctx.recipient lockKey ctx.caller.toU256

/-- The manager's address as the `PUSH32` operand at pc `0x2197`. -/
def managerWord : U256 := 0x000000000004444c5dc75cb358380d2e3de08a90

/-- **What the body's walk reads of the frame**: the certified code, a covered fork, 676 bytes of
call data whose selector is `modifyLiquidities`', whose `bytes` argument starts at offset `0x40`
and is `0x240` bytes long, and whose deadline word `d` the block's timestamp does not exceed; and
a frame that is not static (the lock is written). -/
structure Req (ctx : CallContext) (d : U256) : Prop where
  code : ctx.code = code
  fork : ctx.block.fork ∈ Blanc.Chain.forks
  size : ctx.calldata.length = 676
  sel : SelectorIs ctx.calldata
  off : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x4) 32 0) = 0x40
  len : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x44) 32 0) = 0x240
  deadline : Bytes.toU256 (ctx.calldata.sliceD (U256.toNat 0x24) 32 0) = d
  live : U256.gtCheck ctx.block.timestamp d = 0
  notStatic : ctx.isStatic = false

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

theorem Req.sizeWord {d : U256} (R : Req ctx d) : ctx.calldata.length.toU256 = 0x2a4 := by
  rw [R.size]
  rfl

/-! ### Decoding through the code's trie

`GasEntry` decodes by kernel evaluation of `ByteArray.getOp` over the 23,877 bytes, which costs
a declaration its heartbeat budget in about ten steps. The body's steps decode through the
certified trie of the same bytes (`codeTrie`, `getOpT_eq`), which reads one window. -/

theorem nextAt_of_agree {code : ByteArray} {dec : Nat → Option Op}
    (hd : ∀ pc, dec pc = code.getOp pc) {pc : Nat} {n : NextOp} (h : nextAtD dec pc n = true) :
    nextAt code pc n = true := by
  unfold nextAtD at h
  unfold nextAt
  rw [← hd]
  exact h

theorem jumpAt_of_agree {code : ByteArray} {dec : Nat → Option Op}
    (hd : ∀ pc, dec pc = code.getOp pc) {pc : Nat} {j : JumpOp} (h : jumpAtD dec pc j = true) :
    jumpAt code pc j = true := by
  unfold jumpAtD at h
  unfold jumpAt
  rw [← hd]
  exact h

theorem nextAt_trie {pc : Nat} {n : NextOp}
    (h : nextAtD (getOpT 15 codeTrie.bytes) pc n = true) : nextAt code pc n = true :=
  nextAt_of_agree (getOpT_eq codeTrie) h

theorem jumpAt_trie {pc : Nat} {j : JumpOp}
    (h : jumpAtD (getOpT 15 codeTrie.bytes) pc j = true) : jumpAt code pc j = true :=
  jumpAt_of_agree (getOpT_eq codeTrie) h

theorem jd2b7 : jumpdestOk code (0x2b7 : U256).toNat = true := by decide +kernel

theorem jd20f1 : jumpdestOk code (0x20f1 : U256).toNat = true := by decide +kernel

theorem jd23c0 : jumpdestOk code (0x23c0 : U256).toNat = true := by decide +kernel

theorem jd218b : jumpdestOk code (0x218b : U256).toNat = true := by decide +kernel

/-! ### The memory the body builds: the `unlock(bytes)` call data at `0x80` -/

/-- The selector word of `unlock(bytes)` (`0x48c89491`, left-aligned) written at `0x80`. -/
abbrev mem1 : Memory := mem0.write (U256.toNat 0x80)
  (U256.toBytes 0x48c8949100000000000000000000000000000000000000000000000000000000)

/-- The offset word `0x20` of the `bytes` argument written at `0x84`. -/
abbrev mem2 : Memory := mem1.write (U256.toNat 0x84) (U256.toBytes 0x20)

/-- The length word `0x240` written at `0xa4`. -/
abbrev mem3 : Memory := mem2.write (U256.toNat 0xa4) (U256.toBytes 0x240)

/-- The 576 bytes of the `bytes` argument copied from the call data to `0xc4`. -/
def mem4 (cd : Bytes) : Memory :=
  mem3.write (U256.toNat 0xc4) (cd.sliceD (U256.toNat 0x64) (U256.toNat 0x240) 0)

/-- A zero word written after the copied bytes, at `0x304`: the memory at the `CALL`. -/
def mem5 (cd : Bytes) : Memory := (mem4 cd).write (U256.toNat 0x304) (U256.toBytes 0x0)

theorem mem3_size : mem3.size = 224 := by decide +kernel

theorem sliceD_length (cd : Bytes) (m n : Nat) : (cd.sliceD m n 0).length = n := by
  unfold List.sliceD
  exact List.takeD_length _ _ _

/-- Twenty-five words after the copy. -/
theorem mem4_size (cd : Bytes) : (mem4 cd).size = 800 := by
  unfold mem4
  rw [MemoryEffect.write_size (by rw [mem3_size]; decide), sliceD_length, mem3_size]
  decide +kernel

/-- Twenty-six words at the `CALL`. -/
theorem mem5_size (cd : Bytes) : (mem5 cd).size = 832 := by
  unfold mem5
  rw [MemoryEffect.write_size (by rw [mem4_size]; decide), mem4_size]
  decide +kernel

/-- The bytes a read returns are the window of the memory's data. -/
theorem read_fst (m : Memory) (i n : Nat) : (m.read i n).1 = Array.sliceD m.data i n 0 := rfl

/-- **The `unlock(bytes)` call data the body builds**: the 644 bytes at `0x80` of the memory at
the `CALL` are the selector `0x48c89491`, the offset word `0x20`, the length word `0x240`, and
the 576 bytes of the `bytes` argument, copied from the call data at `0x64`. -/
theorem mem5_unlock_calldata (cd : Bytes) :
    Array.sliceD (mem5 cd).data (U256.toNat 0x80) (U256.toNat 0x284) 0 =
      [0x48, 0xc8, 0x94, 0x91] ++ U256.toBytes 0x20 ++ U256.toBytes 0x240 ++
        cd.sliceD (U256.toNat 0x64) (U256.toNat 0x240) 0 := by
  have h54 : ∀ lo hi, hi ≤ U256.toNat 0x304 → (mem5 cd).AgreeOn lo hi (mem4 cd) :=
    fun lo hi h => Memory.agreeOn_write_of_disjoint (mem4 cd) (U256.toNat 0x304) lo hi
      (U256.toBytes 0x0) (Or.inr h)
  have h43 : ∀ lo hi, hi ≤ U256.toNat 0xc4 → (mem4 cd).AgreeOn lo hi mem3 :=
    fun lo hi h => Memory.agreeOn_write_of_disjoint mem3 (U256.toNat 0xc4) lo hi
      (cd.sliceD (U256.toNat 0x64) (U256.toNat 0x240) 0) (Or.inr h)
  have h53 : ∀ lo hi, hi ≤ U256.toNat 0xc4 → (mem5 cd).AgreeOn lo hi mem3 :=
    fun lo hi h => (h54 lo hi (Nat.le_trans h (by decide +kernel))).trans (h43 lo hi h)
  have hA : ((mem5 cd).read (U256.toNat 0x80) 4).1 = [0x48, 0xc8, 0x94, 0x91] := by
    rw [Memory.read_eq_of_agreeOn (h53 _ _ (by decide +kernel))]
    decide +kernel
  have hB : ((mem5 cd).read (U256.toNat 0x80 + 4) 32).1 = U256.toBytes 0x20 := by
    rw [Memory.read_eq_of_agreeOn (h53 _ _ (by decide +kernel))]
    decide +kernel
  have hC : ((mem5 cd).read (U256.toNat 0x80 + 4 + 32) 32).1 = U256.toBytes 0x240 := by
    rw [Memory.read_eq_of_agreeOn (h53 _ _ (by decide +kernel))]
    decide +kernel
  have hD : ((mem5 cd).read (U256.toNat 0x80 + 4 + 32 + 32) (U256.toNat 0x240)).1 =
      cd.sliceD (U256.toNat 0x64) (U256.toNat 0x240) 0 := by
    rw [show U256.toNat 0x80 + 4 + 32 + 32 = U256.toNat 0xc4 from by decide +kernel,
      Memory.read_eq_of_agreeOn (h54 _ _ (by decide +kernel))]
    have hw := Memory.read_write_exact mem3 (U256.toNat 0xc4)
      (cd.sliceD (U256.toNat 0x64) (U256.toNat 0x240) 0)
    rw [sliceD_length] at hw
    exact hw
  rw [← read_fst, show U256.toNat 0x284 = 4 + 32 + 32 + U256.toNat 0x240 from by decide +kernel,
    Memory.read_append, Memory.read_append, Memory.read_append, hA, hB, hC, hD]

/-! ### The eight stretches, pc `0x20c5` to `0x21ba` -/

/-- The body's head (pc `0x20c5` to `0x2b7`, 87 gas): the call data is long enough for the two
arguments, the `bytes` offset is in range, and the decoder of the `bytes` argument is entered. -/
theorem body_head {s : Frame.State} {G : Nat} {d : U256} (R : Req ctx d)
    (h202 : Sh W s [selML] mem0 G 880)
    (hg : 967 ≤ G)
    (k : ∀ s', Sh W s' [0x44, 0x2a4, 0x20f1, selML]
      mem0 G 967 → Reach ⟨0x2b7, ctx, s'⟩ P) :
    Reach ⟨0x20c5, ctx, s⟩ P := by
  have hc := R.code
  refine h202.jumpdest hc (pc := 0x20c5) (jumpAt_trie (by decide +kernel)) (by omega) 881 rfl fun
    s203 h203 => ?_
  refine h203.push hc (pc := 0x20c6) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 884 (by decide +kernel) rfl fun s204 h204 => ?_
  refine h204.push hc (pc := 0x20c8) [0x03] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x3 887 (by decide +kernel) rfl fun s205 h205 => ?_
  refine h205.un hc (op := .not) rfl (pc := 0x20ca) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffc (by decide +kernel) 890 rfl
    fun s206 h206 => ?_
  refine h206.calldatasize hc (pc := 0x20cb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 892 rfl fun s207 h207r => ?_
  have h207 := h207r.top_eq R.sizeWord
  refine h207.bin hc (op := .add) rfl (pc := 0x20cc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2a0 (by decide +kernel) 895 rfl fun s208 h208 => ?_
  refine h208.bin hc (op := .slt) rfl (pc := 0x20cd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 898 rfl fun s209 h209 => ?_
  refine h209.push hc (pc := 0x20ce) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 901 (by decide +kernel) rfl fun s210 h210 => ?_
  refine h210.jumpi_fall hc (pc := 0x20d1) (jumpAt_trie (by decide +kernel)) (by omega) 911 rfl fun
    s211 h211 => ?_
  refine h211.push hc (pc := 0x20d2) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 914 (by decide +kernel) rfl fun s212 h212 => ?_
  refine h212.calldataload hc (pc := 0x20d4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 917 rfl fun s213 h213r => ?_
  have h213 := h213r.top_eq R.off
  refine h213.push hc (pc := 0x20d5) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 920 (by decide +kernel) rfl fun s214 h214 => ?_
  refine h214.dup hc 1 (v := 0x40) rfl (pc := 0x20de) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 923 rfl fun s215 h215 => ?_
  refine h215.bin hc (op := .gt) rfl (pc := 0x20df) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 926 rfl fun s216 h216 => ?_
  refine h216.push hc (pc := 0x20e0) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 929 (by decide +kernel) rfl fun s217 h217 => ?_
  refine h217.jumpi_fall hc (pc := 0x20e3) (jumpAt_trie (by decide +kernel)) (by omega) 939 rfl fun
    s218 h218 => ?_
  refine h218.push hc (pc := 0x20e4) [0x20, 0xf1] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20f1 942 (by decide +kernel) rfl fun s219 h219 => ?_
  refine h219.swap hc 0 (S' := [0x40, 0x20f1, selML]) rfl (pc := 0x20e7)
    (nextAt_trie (by decide +kernel))
    (by omega) 945 rfl fun s220 h220 => ?_
  refine h220.calldatasize hc (pc := 0x20e8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 947 rfl fun s221 h221r => ?_
  have h221 := h221r.top_eq R.sizeWord
  refine h221.swap hc 0 (S' := [0x40, 0x2a4, 0x20f1, selML]) rfl (pc := 0x20e9)
    (nextAt_trie (by decide +kernel))
    (by omega) 950 rfl fun s222 h222 => ?_
  refine h222.push hc (pc := 0x20ea) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 953 (by decide +kernel) rfl fun s223 h223 => ?_
  refine h223.bin hc (op := .add) rfl (pc := 0x20ec) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x44 (by decide +kernel) 956 rfl fun s224 h224 => ?_
  refine h224.push hc (pc := 0x20ed) [0x02, 0xb7] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2b7 959 (by decide +kernel) rfl fun s225 h225 => ?_
  refine h225.jump hc (pc := 0x20f0) (jumpAt_trie (by decide +kernel)) jd2b7 (by omega) 0x2b7 967
    (by decide +kernel) rfl fun s226 h226 => ?_
  exact k _ h226

/-- The `bytes` decoder, first half (pc `0x2b7` to `0x2d6`, 66 gas): the offset leaves room for the
length word, and the length read is in range. -/
theorem decode_bytes_a {s : Frame.State} {G : Nat} {d : U256} (R : Req ctx d)
    (h226 : Sh W s [0x44, 0x2a4, 0x20f1, selML] mem0 G 967)
    (hg : 1033 ≤ G)
    (k : ∀ s', Sh W s' [0x2a4, 0x20f1, 0x240, 0x44, selML]
      mem0 G 1033 → Reach ⟨0x2d6, ctx, s'⟩ P) :
    Reach ⟨0x2b7, ctx, s⟩ P := by
  have hc := R.code
  refine h226.jumpdest hc (pc := 0x2b7) (jumpAt_trie (by decide +kernel)) (by omega) 968 rfl fun
    s227 h227 => ?_
  refine h227.swap hc 1 (S' := [0x20f1, 0x2a4, 0x44, selML]) rfl (pc := 0x2b8)
    (nextAt_trie (by decide +kernel))
    (by omega) 971 rfl fun s228 h228 => ?_
  refine h228.dup hc 1 (v := 0x2a4) rfl (pc := 0x2b9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 974 rfl fun s229 h229 => ?_
  refine h229.push hc (pc := 0x2ba) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 977 (by decide +kernel) rfl fun s230 h230 => ?_
  refine h230.dup hc 4 (v := 0x44) rfl (pc := 0x2bc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 980 rfl fun s231 h231 => ?_
  refine h231.bin hc (op := .add) rfl (pc := 0x2bd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x63 (by decide +kernel) 983 rfl fun s232 h232 => ?_
  refine h232.bin hc (op := .slt) rfl (pc := 0x2be) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x1 (by decide +kernel) 986 rfl fun s233 h233 => ?_
  refine h233.un hc (op := .iszero) rfl (pc := 0x2bf) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 989 rfl fun s234 h234 => ?_
  refine h234.push hc (pc := 0x2c0) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 992 (by decide +kernel) rfl fun s235 h235 => ?_
  refine h235.jumpi_fall hc (pc := 0x2c3) (jumpAt_trie (by decide +kernel)) (by omega) 1002 rfl fun
    s236 h236 => ?_
  refine h236.dup hc 2 (v := 0x44) rfl (pc := 0x2c4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1005 rfl fun s237 h237 => ?_
  refine h237.calldataload hc (pc := 0x2c5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1008 rfl fun s238 h238r => ?_
  have h238 := h238r.top_eq R.len
  refine h238.swap hc 1 (S' := [0x2a4, 0x20f1, 0x240, 0x44, selML]) rfl (pc := 0x2c6)
    (nextAt_trie (by decide +kernel))
    (by omega) 1011 rfl fun s239 h239 => ?_
  refine h239.push hc (pc := 0x2c7) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff] (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffff 1014 (by decide +kernel) rfl fun s240 h240 => ?_
  refine h240.dup hc 3 (v := 0x240) rfl (pc := 0x2d0) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1017 rfl fun s241 h241 => ?_
  refine h241.bin hc (op := .gt) rfl (pc := 0x2d1) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1020 rfl fun s242 h242 => ?_
  refine h242.push hc (pc := 0x2d2) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 1023 (by decide +kernel) rfl fun s243 h243 => ?_
  refine h243.jumpi_fall hc (pc := 0x2d5) (jumpAt_trie (by decide +kernel)) (by omega) 1033 rfl fun
    s244 h244 => ?_
  exact k _ h244

/-- The `bytes` decoder, second half (pc `0x2d6` to `0x20f1`, 48 gas): the data ends inside the call
data; back in the body with the data's offset `0x64` and length `0x240`. -/
theorem decode_bytes_b {s : Frame.State} {G : Nat} {d : U256} (R : Req ctx d)
    (h244 : Sh W s [0x2a4, 0x20f1, 0x240, 0x44, selML] mem0 G 1033)
    (hg : 1081 ≤ G)
    (k : ∀ s', Sh W s' [0x240, 0x64, selML]
      mem0 G 1081 → Reach ⟨0x20f1, ctx, s'⟩ P) :
    Reach ⟨0x2d6, ctx, s⟩ P := by
  have hc := R.code
  refine h244.push hc (pc := 0x2d6) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1036 (by decide +kernel) rfl fun s245 h245 => ?_
  refine h245.dup hc 3 (v := 0x240) rfl (pc := 0x2d8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1039 rfl fun s246 h246 => ?_
  refine h246.dup hc 1 (v := 0x20) rfl (pc := 0x2d9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1042 rfl fun s247 h247 => ?_
  refine h247.dup hc 6 (v := 0x44) rfl (pc := 0x2da) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1045 rfl fun s248 h248 => ?_
  refine h248.bin hc (op := .add) rfl (pc := 0x2db) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x64 (by decide +kernel) 1048 rfl fun s249 h249 => ?_
  refine h249.swap hc 5 (S' := [0x44, 0x240, 0x20, 0x2a4, 0x20f1, 0x240, 0x64, selML]) rfl (pc :=
    0x2dc) (nextAt_trie (by decide +kernel))
    (by omega) 1051 rfl fun s250 h250 => ?_
  refine h250.bin hc (op := .add) rfl (pc := 0x2dd) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x284 (by decide +kernel) 1054 rfl fun s251 h251 => ?_
  refine h251.bin hc (op := .add) rfl (pc := 0x2de) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2a4 (by decide +kernel) 1057 rfl fun s252 h252 => ?_
  refine h252.bin hc (op := .gt) rfl (pc := 0x2df) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 (by decide +kernel) 1060 rfl fun s253 h253 => ?_
  refine h253.push hc (pc := 0x2e0) [0x02, 0xa6] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x2a6 1063 (by decide +kernel) rfl fun s254 h254 => ?_
  refine h254.jumpi_fall hc (pc := 0x2e3) (jumpAt_trie (by decide +kernel)) (by omega) 1073 rfl fun
    s255 h255 => ?_
  refine h255.jump hc (pc := 0x2e4) (jumpAt_trie (by decide +kernel)) jd20f1 (by omega) 0x20f1 1081
    (by decide +kernel) rfl fun s256 h256 => ?_
  exact k _ h256

/-- The lock and the deadline (pc `0x20f1` to `0x214e`, 267 gas): the deadline word is read, the
lock's transient word is read and its low 160 bits found zero (`LockClear`), the caller is
written into the lock (`lockedWorld`), and the deadline is found not passed. -/
theorem lock_and_deadline {s : Frame.State} {G : Nat} {d : U256} (R : Req ctx d) (hlock : LockClear
    W ctx)
    (h256 : Sh W s [0x240, 0x64, selML] mem0 G 1081)
    (hg : 1348 ≤ G)
    (k : ∀ s', Sh (lockedWorld W ctx) s' [d, 0x240, 0x64, selML]
      mem0 G 1348 → Reach ⟨0x214e, ctx, s'⟩ P) :
    Reach ⟨0x20f1, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  have hacc := forks_access _ R.fork
  refine h256.jumpdest hc (pc := 0x20f1) (jumpAt_trie (by decide +kernel)) (by omega) 1082 rfl fun
    s257 h257 => ?_
  refine h257.push hc (pc := 0x20f2) [0x24] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x24 1085 (by decide +kernel) rfl fun s258 h258 => ?_
  refine h258.calldataload hc (pc := 0x20f4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1088 rfl fun s259 h259r => ?_
  have h259 := h259r.top_eq R.deadline
  refine h259.push hc (pc := 0x20f5) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 1091 (by decide +kernel) rfl fun s260 h260 => ?_
  refine h260.push hc (pc := 0x20f7) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 1094 (by decide +kernel) rfl fun s261 h261 => ?_
  refine h261.push hc (pc := 0x20f9) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 1097 (by decide +kernel) rfl fun s262 h262 => ?_
  refine h262.shl hc (pc := 0x20fb) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 1100 rfl fun s263 h263 => ?_
  refine h263.bin hc (op := .sub) rfl (pc := 0x20fc) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 1103 rfl fun s264 h264 => ?_
  refine h264.push hc (pc := 0x20fd) [0x0a, 0xed, 0xd6, 0xbd, 0xe1, 0x0e, 0x3a, 0xa2, 0xad, 0xec,
    0x09, 0x2b, 0x02, 0xa3, 0xe3, 0xe8, 0x05, 0x79, 0x55, 0x16, 0xcd, 0xa4, 0x1f, 0x27, 0xaa, 0x14,
    0x5b, 0x8f, 0x30, 0x0a, 0xf8, 0x7a] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    lockKey 1106 (by decide +kernel) rfl fun s265 h265 => ?_
  refine h265.tload hc (pc := 0x211e) (nextAt_trie (by decide +kernel)) hacc.1 (by omega)
    (of_decide_eq_true rfl) 1206 rfl fun s266 h266 => ?_
  refine h266.bin hc (op := .and) rfl (pc := 0x211f) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 hlock 1209 rfl fun s267 h267 => ?_
  refine h267.push hc (pc := 0x2120) [0x15, 0xa4] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x15a4 1212 (by decide +kernel) rfl fun s268 h268 => ?_
  refine h268.jumpi_fall hc (pc := 0x2123) (jumpAt_trie (by decide +kernel)) (by omega) 1222 rfl
    fun s269 h269 => ?_
  refine h269.caller hc (pc := 0x2124) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1224 rfl fun s270 h270 => ?_
  refine h270.push hc (pc := 0x2125) [0x0a, 0xed, 0xd6, 0xbd, 0xe1, 0x0e, 0x3a, 0xa2, 0xad, 0xec,
    0x09, 0x2b, 0x02, 0xa3, 0xe3, 0xe8, 0x05, 0x79, 0x55, 0x16, 0xcd, 0xa4, 0x1f, 0x27, 0xaa, 0x14,
    0x5b, 0x8f, 0x30, 0x0a, 0xf8, 0x7a] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    lockKey 1227 (by decide +kernel) rfl fun s271 h271 => ?_
  refine h271.tstore hc (pc := 0x2146) (nextAt_trie (by decide +kernel)) hacc.1 R.notStatic
    (by omega) 1327 rfl fun s272 h272 => ?_
  refine h272.dup hc 0 (v := d) rfl (pc := 0x2147) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1330 rfl fun s273 h273 => ?_
  refine h273.timestamp hc (pc := 0x2148) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1332 rfl fun s274 h274 => ?_
  refine h274.bin hc (op := .gt) rfl (pc := 0x2149) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x0 R.live 1335 rfl fun s275 h275 => ?_
  refine h275.push hc (pc := 0x214a) [0x22, 0x1d] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x221d 1338 (by decide +kernel) rfl fun s276 h276 => ?_
  refine h276.jumpi_fall hc (pc := 0x214d) (jumpAt_trie (by decide +kernel)) (by omega) 1348 rfl
    fun s277 h277 => ?_
  exact k _ h277

/-- The head of the `unlock` call data (pc `0x214e` to `0x23c0`, 76 gas): the free-memory pointer
is read, the selector word and the offset word `0x20` are written, and the `bytes` encoder is
entered. -/
theorem unlock_head {s : Frame.State} {G : Nat} {d : U256} (R : Req ctx d)
    (h277 : Sh (lockedWorld W ctx) s [d, 0x240, 0x64, selML] mem0 G 1348)
    (hg : 1424 ≤ G)
    (k : ∀ s', Sh (lockedWorld W ctx) s' [0x64, 0x240, 0xa4, 0x218b, 0x80, 0x80, 0x0, 0x80, d,
    0x240, 0x64, selML]
      mem2 G 1424 → Reach ⟨0x23c0, ctx, s'⟩ P) :
    Reach ⟨0x214e, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h277.push hc (pc := 0x214e) [0x40] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x40 1351 (by decide +kernel) rfl fun s278 h278 => ?_
  refine h278.mload hc (pc := 0x2150) (nextAt_trie (by decide +kernel)) (by decide +kernel)
    (by omega) (of_decide_eq_true rfl)
    0x80 (by decide +kernel) 1354 rfl fun s279 h279 => ?_
  refine h279.push hc (pc := 0x2151) [0x48, 0xc8, 0x94, 0x91, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0x48c8949100000000000000000000000000000000000000000000000000000000 1357 (by decide +kernel) rfl
    fun s280 h280 => ?_
  refine h280.dup hc 1 (v := 0x80) rfl (pc := 0x2172) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1360 rfl fun s281 h281 => ?_
  refine h281.mstore hc (pc := 0x2173) (nextAt_trie (by decide +kernel)) (k := 9)
    (by decide +kernel) (by omega) 1369 rfl fun s282 h282 => ?_
  refine h282.push hc (pc := 0x2174) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1372 (by decide +kernel) rfl fun s283 h283 => ?_
  refine h283.push hc (pc := 0x2176) [0x04] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x4 1375 (by decide +kernel) rfl fun s284 h284 => ?_
  refine h284.dup hc 2 (v := 0x80) rfl (pc := 0x2178) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1378 rfl fun s285 h285 => ?_
  refine h285.bin hc (op := .add) rfl (pc := 0x2179) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x84 (by decide +kernel) 1381 rfl fun s286 h286 => ?_
  refine h286.mstore hc (pc := 0x217a) (nextAt_trie (by decide +kernel)) (k := 6)
    (by decide +kernel) (by omega) 1387 rfl fun s287 h287 => ?_
  refine h287.push0 hc (pc := 0x217b) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1389 rfl fun s288 h288 => ?_
  refine h288.dup hc 1 (v := 0x80) rfl (pc := 0x217c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1392 rfl fun s289 h289 => ?_
  refine h289.dup hc 0 (v := 0x80) rfl (pc := 0x217d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1395 rfl fun s290 h290 => ?_
  refine h290.push hc (pc := 0x217e) [0x21, 0x8b] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x218b 1398 (by decide +kernel) rfl fun s291 h291 => ?_
  refine h291.push hc (pc := 0x2181) [0x24] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x24 1401 (by decide +kernel) rfl fun s292 h292 => ?_
  refine h292.dup hc 2 (v := 0x80) rfl (pc := 0x2183) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1404 rfl fun s293 h293 => ?_
  refine h293.bin hc (op := .add) rfl (pc := 0x2184) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xa4 (by decide +kernel) 1407 rfl fun s294 h294 => ?_
  refine h294.dup hc 7 (v := 0x240) rfl (pc := 0x2185) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1410 rfl fun s295 h295 => ?_
  refine h295.dup hc 9 (v := 0x64) rfl (pc := 0x2186) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1413 rfl fun s296 h296 => ?_
  refine h296.push hc (pc := 0x2187) [0x23, 0xc0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x23c0 1416 (by decide +kernel) rfl fun s297 h297 => ?_
  refine h297.jump hc (pc := 0x218a) (jumpAt_trie (by decide +kernel)) jd23c0 (by omega) 0x23c0
    1424 (by decide +kernel) rfl fun s298 h298 => ?_
  exact k _ h298

/-- The `bytes` encoder, first half (pc `0x23c0` to `0x23f1`, 155 gas): the length word is written
and the 576 bytes are copied from the call data (112 gas: 3, 54 for 18 words, 55 for the
extension from 7 words to 25). -/
theorem encode_bytes_a {s : Frame.State} {G : Nat} {d : U256} (R : Req ctx d)
    (h298 : Sh (lockedWorld W ctx) s [0x64, 0x240, 0xa4, 0x218b, 0x80, 0x80, 0x0, 0x80, d, 0x240,
    0x64, selML] mem2 G 1424)
    (hg : 1579 ≤ G)
    (k : ∀ s', Sh (lockedWorld W ctx) s' [0x240, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0xa4, 0x20, 0x218b, 0x80,
    0x80, 0x0, 0x80, d, 0x240, 0x64, selML]
      (mem4 ctx.calldata) G 1579 → Reach ⟨0x23f1, ctx, s'⟩ P) :
    Reach ⟨0x23c0, ctx, s⟩ P := by
  have hc := R.code
  refine h298.jumpdest hc (pc := 0x23c0) (jumpAt_trie (by decide +kernel)) (by omega) 1425 rfl fun
    s299 h299 => ?_
  refine h299.push hc (pc := 0x23c1) [0x1f] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1f 1428 (by decide +kernel) rfl fun s300 h300 => ?_
  refine h300.dup hc 2 (v := 0x240) rfl (pc := 0x23c3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1431 rfl fun s301 h301 => ?_
  refine h301.push hc (pc := 0x23c4) [0x20] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x20 1434 (by decide +kernel) rfl fun s302 h302 => ?_
  refine h302.swap hc 4 (S' := [0xa4, 0x240, 0x1f, 0x64, 0x240, 0x20, 0x218b, 0x80, 0x80, 0x0,
    0x80, d, 0x240, 0x64, selML]) rfl (pc := 0x23c6) (nextAt_trie (by decide +kernel))
    (by omega) 1437 rfl fun s303 h303 => ?_
  refine h303.swap hc 3 (S' := [0x240, 0x240, 0x1f, 0x64, 0xa4, 0x20, 0x218b, 0x80, 0x80, 0x0,
    0x80, d, 0x240, 0x64, selML]) rfl (pc := 0x23c7) (nextAt_trie (by decide +kernel))
    (by omega) 1440 rfl fun s304 h304 => ?_
  refine h304.push hc (pc := 0x23c8) [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff,
    0xff, 0xff, 0xff, 0xff, 0xff, 0xe0] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0 1443 (by decide +kernel) rfl
    fun s305 h305 => ?_
  refine h305.swap hc 3 (S' := [0x64, 0x240, 0x240, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0xa4, 0x20, 0x218b, 0x80,
    0x80, 0x0, 0x80, d, 0x240, 0x64, selML]) rfl (pc := 0x23e9) (nextAt_trie (by decide +kernel))
    (by omega) 1446 rfl fun s306 h306 => ?_
  refine h306.dup hc 1 (v := 0x240) rfl (pc := 0x23ea) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1449 rfl fun s307 h307 => ?_
  refine h307.dup hc 6 (v := 0xa4) rfl (pc := 0x23eb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1452 rfl fun s308 h308 => ?_
  refine h308.mstore hc (pc := 0x23ec) (nextAt_trie (by decide +kernel)) (k := 6)
    (by decide +kernel) (by omega) 1458 rfl fun s309 h309 => ?_
  refine h309.dup hc 6 (v := 0x20) rfl (pc := 0x23ed) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1461 rfl fun s310 h310 => ?_
  refine h310.dup hc 6 (v := 0xa4) rfl (pc := 0x23ee) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1464 rfl fun s311 h311 => ?_
  refine h311.bin hc (op := .add) rfl (pc := 0x23ef) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xc4 (by decide +kernel) 1467 rfl fun s312 h312 => ?_
  refine h312.calldatacopy hc (pc := 0x23f0) (nextAt_trie (by decide +kernel)) (k := 112)
    (by decide +kernel) (by omega) 1579 rfl fun s313 h313 => ?_
  exact k _ h313

/-- The `bytes` encoder, second half (pc `0x23f1` to `0x218b`, 46 gas): a zero word is written
after the data (the 26th word of memory), and the padded end `0x304` is returned. -/
theorem encode_bytes_b {s : Frame.State} {G : Nat} {d : U256} (R : Req ctx d)
    (h313 : Sh (lockedWorld W ctx) s [0x240, 0x1f,
    0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0, 0xa4, 0x20, 0x218b, 0x80,
    0x80, 0x0, 0x80, d, 0x240, 0x64, selML] (mem4 ctx.calldata) G 1579)
    (hg : 1625 ≤ G)
    (k : ∀ s', Sh (lockedWorld W ctx) s' [0x304, 0x80, 0x80, 0x0, 0x80, d, 0x240, 0x64, selML]
      (mem5 ctx.calldata) G 1625 → Reach ⟨0x218b, ctx, s'⟩ P) :
    Reach ⟨0x23f1, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h313.push0 hc (pc := 0x23f1) (by decide) (nextAt_trie (by decide +kernel)) hop.1
    (by omega) (of_decide_eq_true rfl) 1581 rfl fun s314 h314 => ?_
  refine h314.dup hc 5 (v := 0x20) rfl (pc := 0x23f2) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1584 rfl fun s315 h315 => ?_
  refine h315.dup hc 2 (v := 0x240) rfl (pc := 0x23f3) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1587 rfl fun s316 h316 => ?_
  refine h316.dup hc 6 (v := 0xa4) rfl (pc := 0x23f4) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1590 rfl fun s317 h317 => ?_
  refine h317.bin hc (op := .add) rfl (pc := 0x23f5) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2e4 (by decide +kernel) 1593 rfl fun s318 h318 => ?_
  refine h318.bin hc (op := .add) rfl (pc := 0x23f6) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x304 (by decide +kernel) 1596 rfl fun s319 h319 => ?_
  refine h319.mstore hc (pc := 0x23f7) (nextAt_trie (by decide +kernel)) (k := 6)
    (by rw [mem4_size]; decide +kernel) (by omega) 1602 rfl fun s320 h320 => ?_
  refine h320.bin hc (op := .add) rfl (pc := 0x23f8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x25f (by decide +kernel) 1605 rfl fun s321 h321 => ?_
  refine h321.bin hc (op := .and) rfl (pc := 0x23f9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x240 (by decide +kernel) 1608 rfl fun s322 h322 => ?_
  refine h322.bin hc (op := .add) rfl (pc := 0x23fa) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x2e4 (by decide +kernel) 1611 rfl fun s323 h323 => ?_
  refine h323.bin hc (op := .add) rfl (pc := 0x23fb) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x304 (by decide +kernel) 1614 rfl fun s324 h324 => ?_
  refine h324.swap hc 0 (S' := [0x218b, 0x304, 0x80, 0x80, 0x0, 0x80, d, 0x240, 0x64, selML]) rfl
    (pc := 0x23fc) (nextAt_trie (by decide +kernel))
    (by omega) 1617 rfl fun s325 h325 => ?_
  refine h325.jump hc (pc := 0x23fd) (jumpAt_trie (by decide +kernel)) jd218b (by omega) 0x218b
    1625 (by decide +kernel) rfl fun s326 h326 => ?_
  exact k _ h326

/-- The operands of the `CALL` (pc `0x218b` to `0x21ba`, 33 gas): input window `0x80`, `0x284`;
output window `0x80`, `0`; no value; the manager's address; and `GAS`, which pushes exactly
`G − 1658`. -/
theorem call_operands {s : Frame.State} {G : Nat} {d : U256} (R : Req ctx d)
    (h326 : Sh (lockedWorld W ctx) s [0x304, 0x80, 0x80, 0x0, 0x80, d, 0x240, 0x64, selML] (mem5
    ctx.calldata) G 1625)
    (hg : 1658 ≤ G)
    (k : ∀ s', Sh (lockedWorld W ctx) s' [(G - 1658).toU256, managerWord, 0x0, 0x80, 0x284, 0x80,
    0x0, 0x80, d, 0x240, 0x64, selML]
      (mem5 ctx.calldata) G 1658 → Reach ⟨0x21ba, ctx, s'⟩ P) :
    Reach ⟨0x218b, ctx, s⟩ P := by
  have hc := R.code
  have hop := forks_opcodes _ R.fork
  refine h326.jumpdest hc (pc := 0x218b) (jumpAt_trie (by decide +kernel)) (by omega) 1626 rfl fun
    s327 h327 => ?_
  refine h327.bin hc (op := .sub) rfl (pc := 0x218c) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0x284 (by decide +kernel) 1629 rfl fun s328 h328 => ?_
  refine h328.dup hc 1 (v := 0x80) rfl (pc := 0x218d) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1632 rfl fun s329 h329 => ?_
  refine h329.dup hc 3 (v := 0x0) rfl (pc := 0x218e) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1635 rfl fun s330 h330 => ?_
  refine h330.push hc (pc := 0x218f) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 1638 (by decide +kernel) rfl fun s331 h331 => ?_
  refine h331.push hc (pc := 0x2191) [0x01] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0x1 1641 (by decide +kernel) rfl fun s332 h332 => ?_
  refine h332.push hc (pc := 0x2193) [0xa0] (by decide) (nextAt_trie (by decide +kernel))
    (by decide) (by omega) (of_decide_eq_true rfl)
    0xa0 1644 (by decide +kernel) rfl fun s333 h333 => ?_
  refine h333.shl hc (pc := 0x2195) (nextAt_trie (by decide +kernel)) hop.2 (by omega)
    (of_decide_eq_true rfl)
    0x10000000000000000000000000000000000000000 (by decide +kernel) 1647 rfl fun s334 h334 => ?_
  refine h334.bin hc (op := .sub) rfl (pc := 0x2196) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    0xffffffffffffffffffffffffffffffffffffffff (by decide +kernel) 1650 rfl fun s335 h335 => ?_
  refine h335.push hc (pc := 0x2197) [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x04, 0x44, 0x4c, 0x5d, 0xc7, 0x5c, 0xb3, 0x58, 0x38,
    0x0d, 0x2e, 0x3d, 0xe0, 0x8a, 0x90] (by decide) (nextAt_trie (by decide +kernel)) (by decide)
    (by omega) (of_decide_eq_true rfl)
    managerWord 1653 (by decide +kernel) rfl fun s336 h336 => ?_
  refine h336.bin hc (op := .and) rfl (pc := 0x21b8) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl)
    managerWord (by decide +kernel) 1656 rfl fun s337 h337 => ?_
  refine h337.gasop hc (pc := 0x21b9) (nextAt_trie (by decide +kernel)) (by omega)
    (of_decide_eq_true rfl) 1658 rfl fun s338 h338 => ?_
  exact k _ h338


/-! ### The `CALL` of the manager's `unlock` -/

/-- **The child the `CALL` at pc `0x21ba` opens**, for an account access priced `acc` (100 when
the manager is warm, 2600 when it is cold): a call of the manager with no value, in a frame as
static as its caller, on the 644 bytes at `0x80` (the `unlock(bytes)` call data), with all but
one sixty-fourth of what the access leaves of `G − 1658`; and the caller's checkpoint
(`callCheckpoint`), which has paid the grant and the access. -/
def unlockChild (ctx : CallContext) (W : World) (s : Frame.State) (G : Nat) (d : U256)
    (acc : Nat) : Frame :=
  ⟨callMessage ctx (except64th (G - 1658 - acc)) 0 ctx.recipient managerWord.toAddress
      managerWord.toAddress true false
      (Array.sliceD (mem5 ctx.calldata).data (U256.toNat 0x80) (U256.toNat 0x284) 0)
      (W.state.get managerWord.toAddress).code false,
    callCheckpoint s managerWord.toAddress [0x80, d, 0x240, 0x64, selML]
      (except64th (G - 1658 - acc) + acc)
      [(U256.toNat 0x80, U256.toNat 0x284), (U256.toNat 0x80, U256.toNat 0x0)]⟩

/-- **The bounded grant**: whatever the access costs, the child gets at least
`except64th (G − 4258)`: `1658` of own code to the `CALL` and at most `2600` for the access. -/
theorem unlockChild_gas_ge {s : Frame.State} {G : Nat} {d : U256} {acc : Nat} (hacc : acc ≤ 2600) :
    except64th (G - 4258) ≤ (unlockChild ctx W s G d acc).message.gas :=
  except64th_mono (by omega)

/-- **The `CALL` step.** At pc `0x21ba` with the operands the walk leaves, the manager's code not
a delegation designator, depth left and `4258 ≤ G < 2^256`: the step opens `unlockChild` for an
access price of at most `2600`. The requested gas is the `GAS` word, exactly `G − 1658`, which
covers what is left; the two windows are inside the 26 words of memory, so the extension is
free; no value moves, so neither the balance nor the static flag is tested. -/
theorem call_step {s : Frame.State} {G : Nat} {d : U256} (R : Req ctx d)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (hG : G < 2 ^ 256)
    (h : Sh (lockedWorld W ctx) s
      [(G - 1658).toU256, managerWord, 0x0, 0x80, 0x284, 0x80, 0x0, 0x80, d, 0x240, 0x64, selML]
      (mem5 ctx.calldata) G 1658)
    (hg : 4258 ≤ G) :
    ∃ acc, acc ≤ 2600 ∧ step ⟨0x21ba, ctx, s⟩ = .ok (.spawn (unlockChild ctx W s G d acc)
      ⟨.call (U256.toNat 0x80) (U256.toNat 0x0), false⟩ 0x21bb) := by
  have hacc : ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses ≤ 2600 := by
    rw [show ctx.block.rules.gas = pragueGasSchedule from (forks_gas _ R.fork).1]
    exact accessCost_le_cold _ _
  have hgl : s.machine.gasLeft = G - 1658 := h.gas
  have hcover : G - 1658 ≤ ((G - 1658).toU256).toNat := by
    rw [U256.toNat_toU256_of_lt (by omega)]
  have hext : calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
      [(U256.toNat 0x80, U256.toNat 0x284), (U256.toNat 0x80, U256.toNat 0x0)]) -
        calculateMemoryGasCost s.machine.memory.size = 0 := by
    rw [h.memory, mem5_size]
    decide +kernel
  have hq : MessageCall.gasCostAndChildGas 0 ((G - 1658).toU256).toNat s.machine.gasLeft 0
      (ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses) =
        (except64th (G - 1658 -
            ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses) +
          ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses,
        except64th (G - 1658 -
          ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses)) := by
    have hq := callQuote_eq (gas := ((G - 1658).toU256).toNat) (gasLeft := G - 1658)
      (memoryCost := 0)
      (extraGas := ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses)
      (cs := Gas.callStipend) hcover (by omega)
    rw [Nat.sub_zero] at hq
    rw [hgl]
    exact hq
  have hs := step_call (r := ⟨0x21ba, ctx, s⟩)
    (R.code ▸ getOp_of_nextAt (nextAt_trie (by decide +kernel) :
      nextAt code 0x21ba (.message .call) = true))
    (forks_gas _ R.fork).2 (forks_access _ R.fork).2 h.stack
    (by
      show getDelegatedCodeAddress (Jaune.State.get s.world.state _).code = none
      rw [h.world]
      exact hnd)
    hdepth hext
    (by
      show ctx.block.rules.gas.accessCost managerWord.toAddress s.accessedAddresses + 0 ≤
        s.machine.gasLeft
      rw [hgl]
      omega)
    hq
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state, Nat.add_zero] at hs
  rw [h.memory, h.world] at hs
  exact ⟨_, hacc, hs⟩

/-! ### From pc `0` to the child -/

/-- **From pc `0` to the `CALL` of the manager's `unlock`, and through it: exactly 1658 gas of own
code, and a grant of at least `except64th (G − 4258)`.** A fresh frame of the deployed position
manager (empty stack and memory) in world `W`, under a covered fork, not static, with depth left,
whose call data reads as `Req` says and whose lock is clear (`LockClear`), with the manager's
code not a delegation designator and `4258 ≤ G < 2^256` gas: the frame reaches pc `0x21ba` after
338 own steps with exactly `G − 1658` gas left, the caller written into the lock
(`lockedWorld`), and the `unlock` call data in memory (`mem5`); and its next step opens
`unlockChild` for an access price `acc ≤ 2600`, whose grant is `except64th (G − 1658 − acc)`,
at least `except64th (G − 4258)` (`unlockChild_gas_ge`). -/
theorem to_unlock_call {s : Frame.State} {G : Nat} {d : U256} (R : Req ctx d)
    (hlock : LockClear W ctx)
    (hnd : getDelegatedCodeAddress (W.state.get managerWord.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0) (h : Sh W s [] Memory.empty G 0) (hg : 4258 ≤ G)
    (hG : G < 2 ^ 256) :
    Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x21ba ∧ r.context = ctx ∧
      Sh (lockedWorld W ctx) r.state
        [(G - 1658).toU256, managerWord, 0x0, 0x80, 0x284, 0x80, 0x0, 0x80, d, 0x240, 0x64, selML]
        (mem5 ctx.calldata) G 1658 ∧
      ∃ acc, acc ≤ 2600 ∧ step r = .ok (.spawn (unlockChild ctx W r.state G d acc)
        ⟨.call (U256.toNat 0x80) (U256.toNat 0x0), false⟩ 0x21bb) := by
  refine (entry_exact R.code R.fork R.size R.sel h (by omega)).trans ?_
  rintro ⟨pc, c, st⟩ ⟨hpc, hctx, h202⟩
  dsimp only at hpc hctx h202
  subst hpc hctx
  refine body_head R h202 (by omega) fun s1 h1 => ?_
  refine decode_bytes_a R h1 (by omega) fun s2 h2 => ?_
  refine decode_bytes_b R h2 (by omega) fun s3 h3 => ?_
  refine lock_and_deadline R hlock h3 (by omega) fun s4 h4 => ?_
  refine unlock_head R h4 (by omega) fun s5 h5 => ?_
  refine encode_bytes_a R h5 (by omega) fun s6 h6 => ?_
  refine encode_bytes_b R h6 (by omega) fun s7 h7 => ?_
  refine call_operands R h7 (by omega) fun s8 h8 => ?_
  exact Reach.here ⟨rfl, rfl, h8, call_step R hnd hdepth hG h8 hg⟩

end Blanc.Lift.UniswapV4.PositionManager.GasToCall
