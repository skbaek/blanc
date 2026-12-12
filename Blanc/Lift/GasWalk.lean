import Blanc.Lift.GasReach
import Blanc.Lift.Sound
import Blanc.Lift.CheckFast
import Blanc.Lift.MemFacts
import Jaune.MessageCall.MessageExecution
import Jaune.MessageCall.ResumeFacts

/-!
# The forward gas walk's state and steps (W12, contract-neutral)

`Blanc/Lift/GasReach.lean` computes Jaune's `step` for one instruction of each family. This
module packages a walk over them for any certified code: `Sh W s S m G c` says the frame state
`s` has stack `S`, memory `m`, world `W` and exactly `G − c` gas left, and each combinator takes
one own step of a family and hands the continuation the next shape, so a walk is a chain of
`refine`s with closed numerals for the gas spent. The code is a parameter, fixed by the walk's
`ctx.code = code`; the position manager's walk (`UniswapV4/PositionManager/GasEntry.lean`,
`GasToCall.lean`) and the pool manager's (`UniswapV4/PoolManager/GasUnlock.lean`) are its two
users.

* Decoding: by kernel evaluation of the code's bytes (`dec_push`, `dec_plain`, `dec_jump`), or
  through any decoder that agrees with them (`nextAt_of_agree`, `jumpAt_of_agree`: the
  certified trie of the code).
* `Sh.call_step`: a `CALL` with no value whose requested gas is the `GAS` word and whose windows
  lie inside the memory opens its child with all but one sixty-fourth of what the account access
  leaves, the access priced at most cold (`2600`).
* `callData_window`: the call data a caller builds in memory (a selector, two words and the
  data), read back as the `CALL`'s input window.
* `enter_call_fresh`: a call child that carries no value and whose code address is not a
  precompile enters its code as a fresh frame on its checkpoint's world, with its message's gas.
* Storage, priced without an accessed set: `Sh.sload` counts the cold price `2100` and
  `Sh.sstore` its worst case `22100`; what the step charged less is absorbed into the start
  figure handed to the continuation (`G ≤ G'`), so the count stays a closed numeral, what is left
  is still exactly `G' − c`, and it is at least `G − c`. `Sh` carries no accessed set.
* `Sh.keccak` (a range inside the memory; `twoWords_window` for a mapping slot's two words),
  `Sh.address`, `Sh.binLow` (`SIGNEXTEND` and the other five-gas words), `Sh.regas`, `Sh.shrv`
  and `Sh.sar` (the right shifts handed on as values), `Sh.snd_eq` (a `JUMPI`'s condition
  restated) and `Sh.world_eq`.
* Memory holding words that are variables: `size_mstore`, `wordAt_mstore`, `wordAt_mstore_ne`,
  `read_write_ne`, `read_prefix_of_wordAt`.
-/

namespace Blanc.Lift

open Jaune

/-! ### Decoding, by kernel evaluation of the certified bytes -/

theorem dec_push {code : ByteArray} {pc : Nat} {bs : Bytes} {hb : bs.length ≤ 32} {ctx : CallContext}
    (hc : ctx.code = code) (h : nextAt code pc (.push bs hb) = true) :
    NextOp.At ctx.code pc (.push bs hb) := hc ▸ getOp_of_nextAt h

theorem dec_plain {code : ByteArray} {pc : Nat} {op : PlainOp} {ctx : CallContext}
    (hc : ctx.code = code) (h : nextAt code pc (.plain op) = true) :
    NextOp.At ctx.code pc (.plain op) := hc ▸ getOp_of_nextAt h

theorem dec_next {code : ByteArray} {pc : Nat} {n : NextOp} {ctx : CallContext}
    (hc : ctx.code = code) (h : nextAt code pc n = true) : NextOp.At ctx.code pc n :=
  hc ▸ getOp_of_nextAt h

theorem dec_jump {code : ByteArray} {pc : Nat} {j : JumpOp} {ctx : CallContext}
    (hc : ctx.code = code) (h : jumpAt code pc j = true) :
    ctx.code.getOp pc = some (.jump j) := hc ▸ getOp_of_jumpAt h

theorem jumpable_of {code : ByteArray} {ctx : CallContext} {d : Nat} (hc : ctx.code = code)
    (h : jumpdestOk code d = true) : jumpable ctx.code d = true := by
  rw [hc, jumpable_eq_jumpdestOk]
  exact h

/-! ### The walk's state: stack, memory and gas spent from a start figure

`Sh W s S m G c`: the frame state `s` has stack `S`, memory `m`, world `W`, and exactly `G − c` gas
left, with `c ≤ G`; `c` is a closed numeral along the walk, so no side goal sees a chain of
subtractions. Each combinator below takes one own step of the family and hands the continuation
the next shape. The world is carried because the body reads and writes the lock's transient word
and the `CALL` reads the callee's code; a word, shuffle, memory or jump step keeps it. -/

structure Sh (W : World) (s : Frame.State) (S : List U256) (m : Memory) (G c : Nat) : Prop where
  stack : s.machine.stack = S
  memory : s.machine.memory = m
  gas : s.machine.gasLeft = G - c
  le : c ≤ G
  world : s.world = W

variable {code : ByteArray} {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

theorem Sh.push {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (bs : Bytes) (hb : bs.length ≤ 32)
    (hdec : nextAt code pc (.push bs hb) = true) (hne : bs ≠ []) (hg : c + 3 ≤ G)
    (hr : S.length < 1024)
    (v : U256) (c' : Nat) (hv : bs.toU256 = v)
    (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + bs.length + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_push (r := ⟨pc, ctx, s⟩) (dec_push hc hdec) hne
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack, hv], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega, by omega, h.world⟩)

theorem Sh.push0 {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hb : ([] : Bytes).length ≤ 32)
    (hdec : nextAt code pc (.push [] hb) = true)
    (hon : ctx.block.rules.opcodes.push0 = true) (hg : c + 2 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' (0 :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_push0 (r := ⟨pc, ctx, s⟩) (dec_push hc hdec) hon
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega, h.world⟩)

theorem Sh.binary {pc : Nat} {s : Frame.State} {x y : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: y :: S) m G c) (hc : ctx.code = code) {op : PlainOp}
    {f : U256 → U256 → U256} (hf : PlainOp.family op = .word (WordRow.binary f Gas.veryLow))
    (hdec : nextAt code pc (.plain op) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (f x y :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_binary (r := ⟨pc, ctx, s⟩) hf (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) hr)
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega,
      by omega, h.world⟩)

theorem Sh.unary {pc : Nat} {s : Frame.State} {x : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: S) m G c) (hc : ctx.code = code) {op : PlainOp}
    {f : U256 → U256} (hf : PlainOp.family op = .word (WordRow.unary f Gas.veryLow))
    (hdec : nextAt code pc (.plain op) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (f x :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_unary (r := ⟨pc, ctx, s⟩) hf (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) hr)
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega,
      by omega, h.world⟩)

theorem Sh.calldatasize {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .calldatasize) = true)
    (hg : c + 2 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' (ctx.calldata.length.toU256 :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_context (r := ⟨pc, ctx, s⟩) (op := .calldatasize) rfl (dec_plain hc hdec)
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega, h.world⟩)

theorem Sh.dup {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (n : Fin 16) {v : U256} (hv : S[n.val]? = some v)
    (hdec : nextAt code pc (.plain (.dup n)) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_dup (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) (by dsimp only; rw [h.stack]; exact hv)
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega, by omega, h.world⟩)

theorem Sh.jumpdest {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : jumpAt code pc .jumpdest = true)
    (hg : c + 1 ≤ G) (c' : Nat) (hc' : c + 1 = c')
    (k : ∀ s', Sh W s' S m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_jumpdest (r := ⟨pc, ctx, s⟩) (dec_jump hc hdec)
      (by dsimp only; rw [h.gas]; unfold Gas.jumpdest; omega))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.jumpdest; omega, by omega, h.world⟩)

theorem Sh.jumpi_taken {pc : Nat} {s : Frame.State} {d w : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (d :: w :: S) m G c) (hc : ctx.code = code)
    (hdec : jumpAt code pc .jumpi = true) (hw : w ≠ 0) (hj : jumpdestOk code d.toNat = true)
    (hg : c + 10 ≤ G) (t c' : Nat) (ht : d.toNat = t) (hc' : c + 10 = c')
    (k : ∀ s', Sh W s' S m G c' → Reach ⟨t, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_jumpi_taken (r := ⟨pc, ctx, s⟩) (dec_jump hc hdec) h.stack hw
      (jumpable_of hc hj) (by dsimp only; rw [h.gas]; unfold Gas.high; omega))
    (ht ▸ k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.high; omega, by omega, h.world⟩)

theorem Sh.jumpi_fall {pc : Nat} {s : Frame.State} {d : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (d :: 0 :: S) m G c) (hc : ctx.code = code)
    (hdec : jumpAt code pc .jumpi = true) (hg : c + 10 ≤ G)
    (c' : Nat) (hc' : c + 10 = c')
    (k : ∀ s', Sh W s' S m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_jumpi_fall (r := ⟨pc, ctx, s⟩) (dec_jump hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.high; omega))
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.high; omega, by omega, h.world⟩)

theorem Sh.jump {pc : Nat} {s : Frame.State} {d : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (d :: S) m G c) (hc : ctx.code = code)
    (hdec : jumpAt code pc .jump = true) (hj : jumpdestOk code d.toNat = true)
    (hg : c + 8 ≤ G) (t c' : Nat) (ht : d.toNat = t) (hc' : c + 8 = c')
    (k : ∀ s', Sh W s' S m G c' → Reach ⟨t, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_jump (r := ⟨pc, ctx, s⟩) (dec_jump hc hdec) h.stack (jumpable_of hc hj)
      (by dsimp only; rw [h.gas]; unfold Gas.mid; omega))
    (ht ▸ k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.mid; omega, by omega, h.world⟩)

theorem Sh.calldataload {pc : Nat} {s : Frame.State} {x : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .calldataload) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: S) m G c' →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_calldataload (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) hr)
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega,
      by omega, h.world⟩)

theorem Sh.shr {pc : Nat} {s : Frame.State} {x y : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: y :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .shr) = true)
    (hon : ctx.block.rules.opcodes.shifts = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' ((y >>> x.toNat) :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_shr (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) hon h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) hr)
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega,
      by omega, h.world⟩)

theorem Sh.mstore {pc : Nat} {s : Frame.State} {i y : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (i :: y :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .mstore) = true) {k : Nat}
    (hk : Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses m.size [(i.toNat, 32)]) -
      calculateMemoryGasCost m.size) = k) (hg : c + k ≤ G)
    (c' : Nat) (hc' : c + k = c')
    (kont : ∀ s', Sh W s' S (m.write i.toNat y.toBytes) G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_mstore (r := ⟨pc, ctx, s⟩) (c := k) (dec_plain hc hdec) h.stack
      (by rw [h.memory]; exact hk) (by dsimp only; rw [h.gas]; omega))
    (kont _ ⟨rfl, by dsimp only; rw [h.memory], by dsimp only; rw [h.gas]; omega, by omega, h.world⟩)

/-! ### The walk's steps, continued: the families the body adds -/

/-- The stack restated. -/
theorem Sh.stack_eq {s : Frame.State} {S S' : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (e : S = S') : Sh W s S' m G c := e ▸ h

/-- The top word restated: a read of the call data or a computed word, as its value. -/
theorem Sh.top_eq {s : Frame.State} {a b : U256} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s (a :: S) m G c) (e : a = b) : Sh W s (b :: S) m G c := e ▸ h

/-- The memory restated. -/
theorem Sh.mem_eq {s : Frame.State} {S : List U256} {m m' : Memory} {G c : Nat}
    (h : Sh W s S m G c) (e : m = m') : Sh W s S m' G c := e ▸ h

/-- A binary word step whose result is handed on as its value `v`. -/
theorem Sh.bin {pc : Nat} {s : Frame.State} {x y : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: y :: S) m G c) (hc : ctx.code = code) {op : PlainOp}
    {f : U256 → U256 → U256} (hf : PlainOp.family op = .word (WordRow.binary f Gas.veryLow))
    (hdec : nextAt code pc (.plain op) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : f x y = v) (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.binary hc hf hdec hg hr c' hc' fun s' h' => k s' (h'.top_eq hv)

/-- Execute a three-operand word row and hand its result on as `v`. -/
theorem Sh.tern {pc : Nat} {s : Frame.State} {x y z : U256} {S : List U256} {m : Memory}
    {G c cost : Nat} (h : Sh W s (x :: y :: z :: S) m G c) (hc : ctx.code = code) {op : PlainOp}
    {f : U256 → U256 → U256 → U256} (hf : PlainOp.family op = .word (WordRow.ternary f cost))
    (hdec : nextAt code pc (.plain op) = true) (hg : c + cost ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : f x y z = v) (c' : Nat) (hc' : c + cost = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_ternary (r := ⟨pc, ctx, s⟩) hf (dec_plain hc hdec) h.stack
    (by dsimp only; rw [h.gas]; omega) hr)
    (k _ ⟨by dsimp only [wordPost]; rw [hv], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; omega, by omega, h.world⟩)

/-- A unary word step whose result is handed on as its value `v`. -/
theorem Sh.un {pc : Nat} {s : Frame.State} {x : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: S) m G c) (hc : ctx.code = code) {op : PlainOp}
    {f : U256 → U256} (hf : PlainOp.family op = .word (WordRow.unary f Gas.veryLow))
    (hdec : nextAt code pc (.plain op) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : f x = v) (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.unary hc hf hdec hg hr c' hc' fun s' h' => k s' (h'.top_eq hv)

theorem Sh.shl {pc : Nat} {s : Frame.State} {x y : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: y :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .shl) = true)
    (hon : ctx.block.rules.opcodes.shifts = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : y <<< x.toNat = v) (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_shl (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) hon h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) hr)
    (k _ ⟨by dsimp only [wordPost]; rw [hv], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega, by omega, h.world⟩)

theorem Sh.swap {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (n : Fin 16) {S' : List U256}
    (hsw : Jaune.List.swap S n.val = some S')
    (hdec : nextAt code pc (.plain (.swap n)) = true) (hg : c + 3 ≤ G)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' S' m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_swap (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec)
      (by dsimp only; rw [h.stack]; exact hsw)
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega))
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega,
      by omega, h.world⟩)

theorem Sh.caller {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .caller) = true)
    (hg : c + 2 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' (ctx.caller.toU256 :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_context (r := ⟨pc, ctx, s⟩) (op := .caller) rfl (dec_plain hc hdec)
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega, h.world⟩)

theorem Sh.timestamp {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .timestamp) = true)
    (hg : c + 2 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' (ctx.block.timestamp :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_context (r := ⟨pc, ctx, s⟩) (op := .timestamp) rfl (dec_plain hc hdec)
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega, h.world⟩)

/-- `GAS` pushes what is left after its own charge: exactly `G − c'`. -/
theorem Sh.gasop {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .gas) = true)
    (hg : c + 2 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' ((G - c').toU256 :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_context (r := ⟨pc, ctx, s⟩) (op := .gas) rfl (dec_plain hc hdec)
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack, h.gas, ← hc', Nat.sub_sub]; rfl, h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega, h.world⟩)

/-- `MLOAD` of a word already inside the memory: the word is handed on as its value `v`, and the
memory is unchanged. -/
theorem Sh.mload {pc : Nat} {s : Frame.State} {i : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (i :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .mload) = true)
    (hin : memorySizeAfterAccess m.size i.toNat 32 = m.size)
    (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : Bytes.toU256 (Array.sliceD m.data i.toNat 32 0) = v)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_mload (r := ⟨pc, ctx, s⟩) (c := 3) (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.memory]; simp only [memorySizeAfterAccesses, hin, Nat.sub_self]; rfl)
      (by dsimp only; rw [h.gas]; omega) hr)
    (k _ ⟨by dsimp only; rw [h.memory, hv], by dsimp only; rw [h.memory]; exact Memory.extend_eq_self hin,
      by dsimp only; rw [h.gas]; omega, by omega, h.world⟩)

theorem Sh.calldatacopy {pc : Nat} {s : Frame.State} {d o n : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (d :: o :: n :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .calldatacopy) = true) {k : Nat}
    (hk : Gas.veryLow + Gas.copy * ceilDiv n.toNat 32 + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(d.toNat, n.toNat)]) - calculateMemoryGasCost m.size) = k)
    (hg : c + k ≤ G) (c' : Nat) (hc' : c + k = c')
    (kont : ∀ s', Sh W s' S (m.write d.toNat (ctx.calldata.sliceD o.toNat n.toNat 0)) G c' →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_calldatacopy (r := ⟨pc, ctx, s⟩) (c := k) (dec_plain hc hdec) h.stack
      (by rw [h.memory]; exact hk) (by dsimp only; rw [h.gas]; omega))
    (kont _ ⟨rfl, by dsimp only; rw [h.memory], by dsimp only; rw [h.gas]; omega, by omega,
      h.world⟩)

/-- `TLOAD`: the recipient's transient word in the walk's world, 100 gas. -/
theorem Sh.tload {pc : Nat} {s : Frame.State} {key : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (key :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .tload) = true)
    (hon : ctx.block.rules.opcodes.transient = true) (hg : c + 100 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 100 = c')
    (k : ∀ s', Sh W s' ((W.transientStorage.getD ctx.recipient .empty).get key :: S) m G c' →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_tload (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) hon h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.warmStorageReadCost; omega) hr)
    (k _ ⟨by dsimp only [wordPost]; rw [h.world], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.warmStorageReadCost; omega, by omega,
      h.world⟩)

/-- `TSTORE` in a frame that is not static: the walk's world with the recipient's transient word
written (`tstoreWorld`), 100 gas. -/
theorem Sh.tstore {pc : Nat} {s : Frame.State} {key v : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (key :: v :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .tstore) = true)
    (hon : ctx.block.rules.opcodes.transient = true) (hst : ctx.isStatic = false)
    (hg : c + 100 ≤ G) (c' : Nat) (hc' : c + 100 = c')
    (k : ∀ s', Sh (tstoreWorld W ctx.recipient key v) s' S m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_tstore (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) hon hst h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.warmStorageReadCost; omega))
    (k _ ⟨rfl, h.memory,
      by
        show s.machine.gasLeft - Gas.warmStorageReadCost = G - c'
        rw [h.gas]; unfold Gas.warmStorageReadCost; omega,
      by omega, by rw [← h.world]; rfl⟩)

/-! ### The steps the pool manager's walk adds -/

theorem Sh.callvalue {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .callvalue) = true)
    (hg : c + 2 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' (ctx.value :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_context (r := ⟨pc, ctx, s⟩) (op := .callvalue) rfl (dec_plain hc hdec)
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega, h.world⟩)

theorem Sh.pop {pc : Nat} {s : Frame.State} {x : U256} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s (x :: S) m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .pop) = true)
    (hg : c + 2 ≤ G) (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' S m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_pop (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega))
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega,
      h.world⟩)

/-! ### Decoding through a decoder that agrees with the bytes

Kernel evaluation of `ByteArray.getOp` over a runtime of some twenty thousand bytes costs a
declaration its heartbeat budget in about ten steps. A walk's steps decode through the certified
trie of the same bytes (`CodeTrie`, `getOpT_eq`), which reads one window. -/

theorem nextAt_of_agree {dec : Nat → Option Op}
    (hd : ∀ pc, dec pc = code.getOp pc) {pc : Nat} {n : NextOp} (h : nextAtD dec pc n = true) :
    nextAt code pc n = true := by
  unfold nextAtD at h
  unfold nextAt
  rw [← hd]
  exact h

theorem jumpAt_of_agree {dec : Nat → Option Op}
    (hd : ∀ pc, dec pc = code.getOp pc) {pc : Nat} {j : JumpOp} (h : jumpAtD dec pc j = true) :
    jumpAt code pc j = true := by
  unfold jumpAtD at h
  unfold jumpAt
  rw [← hd]
  exact h

/-! ### Two facts about windows -/

theorem sliceD_length (cd : Bytes) (m n : Nat) : (cd.sliceD m n 0).length = n := by
  unfold List.sliceD
  exact List.takeD_length _ _ _

/-- The bytes a read returns are the window of the memory's data. -/
theorem read_fst (m : Memory) (i n : Nat) : (m.read i n).1 = Array.sliceD m.data i n 0 := rfl

/-- **A call's data built in memory.** Over a memory whose bytes at `b`, `b + 4` and `b + 36` read
a four-byte selector and two words, writing `data` at `b + 68` and then anything at or after the
data's end leaves the window from `b` reading the selector, the two words and the data: the
input window of the `CALL` a caller builds this way. -/
theorem callData_window (m : Memory) (b e : Nat) (sel w1 w2 data z : Bytes)
    (hs : (m.read b 4).1 = sel) (h1 : (m.read (b + 4) 32).1 = w1)
    (h2 : (m.read (b + (4 + 32)) 32).1 = w2) (he : b + (4 + 32 + 32) + data.length ≤ e) :
    Array.sliceD ((m.write (b + (4 + 32 + 32)) data).write e z).data b
        (4 + 32 + 32 + data.length) 0 = sel ++ w1 ++ w2 ++ data := by
  have h54 : ∀ lo hi, hi ≤ e → ((m.write (b + (4 + 32 + 32)) data).write e z).AgreeOn lo hi
      (m.write (b + (4 + 32 + 32)) data) :=
    fun lo hi h => Memory.agreeOn_write_of_disjoint _ e lo hi z (Or.inr h)
  have h43 : ∀ lo hi, hi ≤ b + (4 + 32 + 32) →
      (m.write (b + (4 + 32 + 32)) data).AgreeOn lo hi m :=
    fun lo hi h => Memory.agreeOn_write_of_disjoint m _ lo hi data (Or.inr h)
  have h53 : ∀ lo hi, hi ≤ b + (4 + 32 + 32) →
      ((m.write (b + (4 + 32 + 32)) data).write e z).AgreeOn lo hi m :=
    fun lo hi h => (h54 lo hi (by omega)).trans (h43 lo hi h)
  have hA : (((m.write (b + (4 + 32 + 32)) data).write e z).read b 4).1 = sel := by
    rw [Memory.read_eq_of_agreeOn (h53 _ _ (by omega)), hs]
  have hB : (((m.write (b + (4 + 32 + 32)) data).write e z).read (b + 4) 32).1 = w1 := by
    rw [Memory.read_eq_of_agreeOn (h53 _ _ (by omega)), h1]
  have hC : (((m.write (b + (4 + 32 + 32)) data).write e z).read (b + (4 + 32)) 32).1 = w2 := by
    rw [Memory.read_eq_of_agreeOn (h53 _ _ (by omega)), h2]
  have hD : (((m.write (b + (4 + 32 + 32)) data).write e z).read (b + (4 + 32 + 32))
      data.length).1 = data := by
    rw [Memory.read_eq_of_agreeOn (h54 _ _ he)]
    exact Memory.read_write_exact m _ data
  rw [← read_fst, Memory.read_append, Memory.read_append, Memory.read_append, hA, hB, hC, hD]

/-! ### A `CALL` with no value, at the walk's state -/

/-- **The `CALL` step of a walk.** At an `Sh` whose stack holds the `GAS` word `G − c` (so the
requested gas covers what is left), a callee, no value and two windows inside the memory, under a
covered fork, with the callee's code not a delegation designator, depth left and
`c + 2600 ≤ G < 2^256`: the step opens the child for an access price `acc ≤ 2600`. The child's
message is a call of the callee's code as the callee, from the frame's account, with no value, on
the bytes of the input window, with `except64th (G − c − acc)` gas; the caller's checkpoint
(`callCheckpoint`) has paid that and the access. -/
theorem Sh.call_step {pc : Nat} {s : Frame.State} {callee inI inS outI outS : U256}
    {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s ((G - c).toU256 :: callee :: 0 :: inI :: inS :: outI :: outS :: S) m G c)
    (hc : ctx.code = code) (hdec : nextAt code pc (.message .call) = true)
    (hf : WalkRules ctx.block.fork)
    (hnd : getDelegatedCodeAddress (W.state.get callee.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0)
    (hext : calculateMemoryGasCost (memorySizeAfterAccesses m.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) - calculateMemoryGasCost m.size = 0)
    (hg : c + 2600 ≤ G) (hG : G < 2 ^ 256) :
    ∃ acc, acc ≤ 2600 ∧ step ⟨pc, ctx, s⟩ = .ok (.spawn
      ⟨callMessage ctx (except64th (G - c - acc)) 0 ctx.recipient callee.toAddress
          callee.toAddress true false (Array.sliceD m.data inI.toNat inS.toNat 0)
          (W.state.get callee.toAddress).code false,
        callCheckpoint s callee.toAddress S (except64th (G - c - acc) + acc)
          [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]⟩
      ⟨.call outI.toNat outS.toNat, false⟩ (pc + 1)) := by
  have hacc : ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses ≤ 2600 := by
    rw [show ctx.block.rules.gas = pragueGasSchedule from (forks_gas _ hf).1]
    exact accessCost_le_cold _ _
  have hgl : s.machine.gasLeft = G - c := h.gas
  have hcover : G - c ≤ ((G - c).toU256).toNat := by
    rw [U256.toNat_toU256_of_lt (by omega)]
  have hext' : calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) -
        calculateMemoryGasCost s.machine.memory.size = 0 := by
    rw [h.memory]
    exact hext
  have hq : MessageCall.gasCostAndChildGas 0 ((G - c).toU256).toNat s.machine.gasLeft 0
      (ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses) =
        (except64th (G - c -
            ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses) +
          ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses,
        except64th (G - c -
          ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses)) := by
    have hq := callQuote_eq (gas := ((G - c).toU256).toNat) (gasLeft := G - c)
      (memoryCost := 0)
      (extraGas := ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses)
      (cs := Gas.callStipend) hcover (by omega)
    rw [Nat.sub_zero] at hq
    rw [hgl]
    exact hq
  have hs := Forward.step_call (r := ⟨pc, ctx, s⟩)
    (dec_next hc hdec)
    (forks_gas _ hf).2 (forks_access _ hf).2 h.stack
    (by
      show getDelegatedCodeAddress (Jaune.State.get s.world.state _).code = none
      rw [h.world]
      exact hnd)
    hdepth hext'
    (by
      show ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses + 0 ≤
        s.machine.gasLeft
      rw [hgl]
      omega)
    hq
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state, Nat.add_zero] at hs
  rw [h.memory, h.world] at hs
  exact ⟨_, hacc, hs⟩

/-! ### The walk's steps for storage, hashing and the frame's own address -/

/-- The gas figure restated: a walk that has spent `c` of `G` is a walk that has spent `c'` of
`G'` when `G − c = G' − c'`. -/
theorem Sh.regas {s : Frame.State} {S : List U256} {m : Memory} {G c G' c' : Nat}
    (h : Sh W s S m G c) (hle : c' ≤ G') (e : G - c = G' - c') : Sh W s S m G' c' :=
  ⟨h.stack, h.memory, h.gas.trans e, hle, h.world⟩

/-- A binary word step at the low price (`SIGNEXTEND`, `MUL`, `DIV`, `MOD`), handed on as its
value `v`. -/
theorem Sh.binLow {pc : Nat} {s : Frame.State} {x y : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: y :: S) m G c) (hc : ctx.code = code) {op : PlainOp}
    {f : U256 → U256 → U256} (hf : PlainOp.family op = .word (WordRow.binary f Gas.low))
    (hdec : nextAt code pc (.plain op) = true) (hg : c + 5 ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : f x y = v) (c' : Nat) (hc' : c + 5 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_binary (r := ⟨pc, ctx, s⟩) hf (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.low; omega) hr)
    (k _ ⟨by dsimp only [wordPost]; rw [hv], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.low; omega, by omega, h.world⟩)

/-- The second word restated: the condition a `JUMPI` pops, as its value. -/
theorem Sh.snd_eq {s : Frame.State} {a b b' : U256} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s (a :: b :: S) m G c) (e : b = b') : Sh W s (a :: b' :: S) m G c := e ▸ h

/-- The world restated. -/
theorem Sh.world_eq {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat} {W' : World}
    (h : Sh W s S m G c) (e : W = W') : Sh W' s S m G c := e ▸ h

/-- `SHR`, handed on as its value `v`. -/
theorem Sh.shrv {pc : Nat} {s : Frame.State} {x y : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: y :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .shr) = true)
    (hon : ctx.block.rules.opcodes.shifts = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : y >>> x.toNat = v) (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  h.shr hc hdec hon hg hr c' hc' fun s' h' => k s' (h'.top_eq hv)

/-- `SAR`, handed on as its value `v`. -/
theorem Sh.sar {pc : Nat} {s : Frame.State} {x y : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: y :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .sar) = true)
    (hon : ctx.block.rules.opcodes.shifts = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : U256.arithmeticShiftRight y x.toNat = v) (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_sar (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) hon h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) hr)
    (k _ ⟨by dsimp only [wordPost]; rw [hv], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega, by omega, h.world⟩)

/-- `ADDRESS`: the frame's own account. -/
theorem Sh.address {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .address) = true)
    (hg : c + 2 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' (ctx.recipient.toU256 :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_context (r := ⟨pc, ctx, s⟩) (op := .address) rfl (dec_plain hc hdec)
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega, h.world⟩)

/-- **`SLOAD`, priced cold.** Under a covered fork the recipient's storage word in the walk's
world is pushed. The access costs `100` when the key is warm and `2100` when it is cold; the walk
counts `2100` and hands the continuation a start figure `G'` between `G` and `G + 2000` that
absorbs the difference, so the count stays a closed numeral and what is left is still exactly
`G' − c'`, at least `G − c'`. The walk carries no accessed set: every access is priced cold. -/
theorem Sh.sload {pc : Nat} {s : Frame.State} {key : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (key :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .sload) = true)
    (hf : WalkRules ctx.block.fork) (hg : c + 2100 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2100 = c')
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 →
      Sh W s' ((Jaune.State.get W.state ctx.recipient).storage.get key :: S) m G' c' →
        Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  obtain ⟨s', acc, hacc, hstep, hstk, hmem, hgas, hw⟩ :=
    Forward.step_sload (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) (forks_access _ hf).2 h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.coldSloadCost; omega) hr
  dsimp only at hstk hmem hgas hw
  have hacc' : 100 ≤ acc ∧ acc ≤ 2100 := by
    unfold Gas.warmStorageReadCost Gas.coldSloadCost at hacc
    omega
  refine Reach.next hstep (k s' (G + (2100 - acc)) (by omega) (by omega) ⟨?_, ?_, ?_, by omega, ?_⟩)
  · rw [hstk, h.world]
  · rw [hmem, h.memory]
  · rw [hgas, h.gas]
    omega
  · rw [hw, h.world]

/-- **`SSTORE`, priced at its worst case.** Under a covered fork, in a frame that is not static,
the recipient's storage word is written in the walk's world (`sstoreWorld`). The charge depends
on the slot's original and current words and on its warmth; the walk counts `22100` (a cold slot
set from zero under Prague's schedule) and hands the continuation a start figure `G'` between `G`
and `G + 22100` that absorbs the difference. The refund counter is ignored. -/
theorem Sh.sstore {pc : Nat} {s : Frame.State} {key v : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (key :: v :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .sstore) = true)
    (hf : WalkRules ctx.block.fork) (hst : ctx.isStatic = false)
    (hg : c + 22100 ≤ G) (c' : Nat) (hc' : c + 22100 = c')
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 22100 →
      Sh (sstoreWorld W ctx.recipient key v) s' S m G' c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  obtain ⟨s', cost, hcost, hstep, hstk, hmem, hgas, hw⟩ :=
    Forward.step_sstore (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) (forks_gas _ hf).2
      (forks_access _ hf).2 (forks_sstore _ hf) hst h.stack
      (by dsimp only; rw [h.gas]; omega)
  dsimp only at hstk hmem hgas hw
  refine Reach.next hstep (k s' (G + (22100 - cost)) (by omega) (by omega)
    ⟨hstk, ?_, ?_, by omega, ?_⟩)
  · rw [hmem, h.memory]
  · rw [hgas, h.gas]
    omega
  · rw [hw, h.world]

/-- Emit a log using an already-paid memory window and continue with the same world and memory. -/
theorem Sh.log_paid {pc : Nat} {s : Frame.State} {i n : U256} {topics S : List U256}
    {m : Memory} {G c cost : Nat} {count : Fin 5}
    (h : Sh W s (i :: n :: topics ++ S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain (.log count)) = true) (notStatic : ctx.isStatic = false)
    (length : topics.length = count.val) (paid : memorySizeAfterAccess m.size i.toNat n.toNat = m.size)
    (charge : Gas.log + Gas.logData * n.toNat + Gas.logTopic * count.val = cost)
    (gas : c + cost ≤ G) (c' : Nat) (spent : c + cost = c')
    (k : ∀ t, Sh W t S m G c' → Reach ⟨pc + 1, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_log_paid (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) notStatic h.stack
    length (by dsimp only; rw [h.memory]; exact paid) charge (by dsimp only; rw [h.gas]; omega))
    (k _ ⟨rfl, h.memory, by
      change s.machine.gasLeft - cost = G - c'
      rw [h.gas]
      omega, by omega, h.world⟩)

/-- `KECCAK256` of a range already inside the memory: the digest is handed on as its value `v`,
the memory is unchanged, and the charge is `30` and `6` a word. -/
theorem Sh.keccak {pc : Nat} {s : Frame.State} {i n : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (i :: n :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .keccak256) = true)
    (hin : memorySizeAfterAccess m.size i.toNat n.toNat = m.size) {k : Nat}
    (hk : 30 + 6 * ceilDiv n.toNat 32 = k) (hg : c + k ≤ G) (hr : S.length < 1024)
    (v : U256) (hv : keccakBytes (Array.sliceD m.data i.toNat n.toNat 0) = v)
    (c' : Nat) (hc' : c + k = c')
    (kont : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (Forward.step_keccak256 (r := ⟨pc, ctx, s⟩) (c := k) (dec_plain hc hdec) h.stack
      (by
        dsimp only
        rw [h.memory]
        simp only [memorySizeAfterAccesses, hin, Nat.sub_self]
        exact hk)
      (by dsimp only; rw [h.gas]; omega) hr)
    (kont _ ⟨by dsimp only; rw [h.memory, ← hv]; rfl,
      by dsimp only; rw [h.memory]; exact Memory.extend_eq_self hin,
      by dsimp only; rw [h.gas]; omega, by omega, h.world⟩)

/-- The sixty-four bytes of two adjacent words of memory are the two words' bytes: the window a
mapping slot's `KECCAK256` hashes. -/
theorem twoWords_window (m : Memory) (i : Nat) (a b : U256) (ha : m.wordAt i = a)
    (hb : m.wordAt (i + 32) = b) :
    keccakBytes (Array.sliceD m.data i (32 + 32) 0) = keccakTwoWords a b := by
  unfold keccakTwoWords
  rw [← read_fst, Memory.read_append, Memory.read_wordAt_bytes, Memory.read_wordAt_bytes, ha, hb]

/-! ### Memory that holds words the walk does not know

A walk over call data or storage it does not know writes words into memory whose values are
variables; the kernel then cannot evaluate a size or a read. These facts carry both through a
write: the size by the extension rule, a word read by disjointness. -/

/-- A word written into word-aligned memory extends it as the extension rule says. -/
theorem size_mstore {m : Memory} {n : Nat} (hm : m.size = n) (hal : 32 ∣ n) (i : Nat) (y : U256) :
    (m.write i y.toBytes).size = memorySizeAfterAccess n i 32 := by
  rw [MemoryEffect.write_size (hm ▸ hal), hm]
  rfl

/-- Bytes written inside word-aligned memory leave its size as it was. -/
theorem size_write_of_inside {m : Memory} {n : Nat} (hm : m.size = n) (hal : 32 ∣ n) (i : Nat)
    (bs : Bytes) (hin : memorySizeAfterAccess n i bs.length = n) : (m.write i bs).size = n := by
  rw [MemoryEffect.write_size (hm ▸ hal), hm, hin]

/-- A word read back where it was written. -/
theorem wordAt_mstore (m : Memory) (i : Nat) (y : U256) : (m.write i y.toBytes).wordAt i = y :=
  Memory.wordAt_write_self m i y

/-- A word read away from where a word was written. -/
theorem wordAt_mstore_ne (m : Memory) (i j : Nat) (y : U256) (h : j + 32 ≤ i ∨ i + 32 ≤ j) :
    (m.write j y.toBytes).wordAt i = m.wordAt i :=
  Memory.wordAt_write_disjoint m i j y.toBytes h

/-- Bytes read away from where bytes were written. -/
theorem read_write_ne (m : Memory) (i n j : Nat) (bs : Bytes) (h : j + bs.length ≤ i ∨ i + n ≤ j) :
    ((m.write j bs).read i n).1 = (m.read i n).1 :=
  Memory.read_eq_of_agreeOn (Memory.agreeOn_write_of_disjoint m j i (i + n) bs h)

/-- The first `a` bytes of a word of memory are the first `a` bytes of the word. -/
theorem read_prefix_of_wordAt (m : Memory) (i a : Nat) (y : U256) (ha : a ≤ 32)
    (h : m.wordAt i = y) : (m.read i a).1 = y.toBytes.take a := by
  have e : (m.read i 32).1 = (m.read i a).1 ++ (m.read (i + a) (32 - a)).1 := by
    rw [← Memory.read_append, show a + (32 - a) = 32 by omega]
  rw [← h, ← Memory.read_wordAt_bytes, e, List.take_left' (Memory.read_length m i a)]

/-! ### Entering a call child -/

/-- A call child that carries no value and whose code address is not a precompile under its
rules enters its code, on its checkpoint's world. -/
theorem enter_call {f : Frame} {a : Address} (hk : f.message.kind = .call)
    (hv : f.message.context.value = 0) (hca : f.message.codeAddress = some a)
    (hp : ¬ f.message.context.block.rules.isPrecompile a) :
    enter f = .run (Frame.entered f f.startState f.checkpoint.world) := by
  have hw : f.enteredWorld = f.checkpoint.world := by
    unfold Frame.enteredWorld
    rw [hk]
  have hn : ¬ (f.message.transfersValue ∧ f.message.context.value ≠ 0) := fun h => h.2 hv
  refine MessageExecution.enterWith_eq_run_of_notPrecompile f f.startState f.checkpoint.world a ?_
    hca hp
  unfold Message.transfer
  rw [hw, ite_eq_right hn]

/-- The frame a call child enters is fresh: empty stack and memory, its message's gas, its
checkpoint's world. -/
theorem Sh.entered (f : Frame) :
    Sh f.checkpoint.world (Frame.entered f f.startState f.checkpoint.world).state [] Memory.empty
      f.message.gas 0 :=
  ⟨rfl, rfl, rfl, Nat.zero_le _, rfl⟩

/-- **A call child enters fresh.** A call child that carries no value and whose code address is
not a precompile enters its code at pc `0` in its message's context, with an empty stack and
memory, its message's gas, and its checkpoint's world: the start of that frame's own walk. -/
theorem enter_call_fresh {f : Frame} {a : Address} (hk : f.message.kind = .call)
    (hv : f.message.context.value = 0) (hca : f.message.codeAddress = some a)
    (hp : ¬ f.message.context.block.rules.isPrecompile a) :
    ∃ cr, enter f = .run cr ∧ cr.pc = 0 ∧ cr.context = f.message.context ∧
      Sh f.checkpoint.world cr.state [] Memory.empty f.message.gas 0 :=
  ⟨_, enter_call hk hv hca hp, rfl, rfl, Sh.entered f⟩

/-- One caller instruction that only changes the stack and gas preserves the actual reply. -/
theorem replyWordStep {ctx : CallContext} {s : Frame.State} {W : World}
    {before post : List U256} {m : Memory} {G used cost spent pc nextPc : Nat}
    {output : Bytes} {P : Frame.Running → Prop}
    (h : Sh W s before m G used) (reply : s.machine.returnData = output)
    (advance : step ⟨pc, ctx, s⟩ = .ok (.next nextPc (wordPost s post cost)))
    (gas : spent ≤ G) (spentEq : used + cost = spent)
    (next : ∀ after, Sh W after post m G spent → after.machine.returnData = output →
      Reach ⟨nextPc, ctx, after⟩ P) : Reach ⟨pc, ctx, s⟩ P :=
  Reach.next advance (next _ ⟨rfl, h.memory, by
    change s.machine.gasLeft - cost = G - spent
    rw [h.gas, Nat.sub_sub, spentEq], gas, h.world⟩ reply)

theorem extends_of_inside {m : Memory} {pairs : List (Nat × Nat)}
    (h : memorySizeAfterAccesses m.size pairs = m.size) : m.extends pairs = m := by
  obtain ⟨d, n, wf⟩ := m
  change Memory.mk d (memorySizeAfterAccesses n pairs) _ = Memory.mk d n wf
  rw [Memory.mk.injEq]
  exact ⟨rfl, h⟩

/-- The whole of a list, read as a window, is the list. -/
theorem bytes_window_all (A : Bytes) (d : UInt8) : A.sliceD 0 A.length d = A := by
  unfold List.sliceD
  rw [List.drop_zero, List.takeD_eq_take d (Nat.le_refl _), List.take_length]

/-- Copy a returned slice, charging its exact base, copy and memory costs. -/
theorem Sh.returndatacopyR {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {d o n : U256} {m : Memory} {G c c' charge pc : Nat}
    {output : Bytes} {P : Frame.Running → Prop}
    (h : Sh W s (d :: o :: n :: S) m G c)
    (decode : NextOp.At ctx.code pc (.plain .returndatacopy))
    (reply : s.machine.returnData = output)
    (within : o.toNat + n.toNat ≤ output.length)
    (price : Gas.veryLow + Gas.returnDataCopy * ceilDiv n.toNat 32 +
      (calculateMemoryGasCost (memorySizeAfterAccesses m.size [(d.toNat, n.toNat)]) -
        calculateMemoryGasCost m.size) = charge)
    (gas : c + charge ≤ G) (spent : c + charge = c')
    (k : ∀ t, Sh W t S (m.write d.toNat (output.sliceD o.toNat n.toNat 0)) G c' →
      t.machine.returnData = output → Reach ⟨pc + 1, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  refine Reach.next (Forward.step_returndatacopy (r := ⟨pc, ctx, s⟩) decode h.stack
    (by change _ ≤ s.machine.returnData.length; rw [reply]; exact within)
    (by change Gas.veryLow + Gas.returnDataCopy * ceilDiv n.toNat 32 +
          (calculateMemoryGasCost
              (memorySizeAfterAccesses s.machine.memory.size [(d.toNat, n.toNat)]) -
            calculateMemoryGasCost s.machine.memory.size) = charge
        rw [h.memory]
        exact price)
    (by change charge ≤ s.machine.gasLeft; rw [h.gas]; omega)) ?_
  refine k _ ⟨rfl, ?_, ?_, by omega, h.world⟩ reply
  · dsimp only
    rw [h.memory, reply]
  · change s.machine.gasLeft - charge = G - c'
    rw [h.gas, Nat.sub_sub, spent]

/-- Copy a returned slice, charging its exact base, copy and memory costs. -/
theorem Sh.returndatacopy {ctx : CallContext} {s : Frame.State} {W : World}
    {S : List U256} {d o n : U256} {m : Memory} {G c c' charge pc : Nat}
    {output : Bytes} {P : Frame.Running → Prop}
    (h : Sh W s (d :: o :: n :: S) m G c)
    (decode : NextOp.At ctx.code pc (.plain .returndatacopy))
    (reply : s.machine.returnData = output)
    (within : o.toNat + n.toNat ≤ output.length)
    (price : Gas.veryLow + Gas.returnDataCopy * ceilDiv n.toNat 32 +
      (calculateMemoryGasCost (memorySizeAfterAccesses m.size [(d.toNat, n.toNat)]) -
        calculateMemoryGasCost m.size) = charge)
    (gas : c + charge ≤ G) (spent : c + charge = c')
    (k : ∀ t, Sh W t S (m.write d.toNat (output.sliceD o.toNat n.toNat 0)) G c' →
      Reach ⟨pc + 1, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  exact h.returndatacopyR decode reply within price gas spent fun t sh _ => k t sh

/-- A zero-length `MCOPY` changes neither memory nor the world and costs three gas. -/
theorem Sh.mcopyEmpty {ctx : CallContext} {s : Frame.State} {W : World}
    {d src : U256} {S : List U256} {m : Memory} {G c c' pc : Nat}
    {P : Frame.Running → Prop} (h : Sh W s (d :: src :: 0 :: S) m G c)
    (decode : NextOp.At ctx.code pc (.plain .mcopy))
    (enabled : ctx.block.rules.opcodes.mcopy = true)
    (gas : c + 3 ≤ G) (spent : c + 3 = c')
    (k : ∀ t, Sh W t S m G c' → Reach ⟨pc + 1, ctx, t⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have charge (machine : Machine) : Gas.veryLow + Gas.copy * ceilDiv (0 : U256).toNat 32 +
      machine.memoryExpansionCost [(src.toNat, (0 : U256).toNat), (d.toNat, (0 : U256).toNat)] =
      3 := by
    change 3 + 0 + (calculateMemoryGasCost machine.memory.size -
      calculateMemoryGasCost machine.memory.size) = 3
    rw [Nat.sub_self]
  have enough : 3 ≤ s.machine.gasLeft := by rw [h.gas]; omega
  have advance : step ⟨pc, ctx, s⟩ = .ok (.next (pc + 1) (wordPost s S 3)) := by
    rw [step_of_next (r := ⟨pc, ctx, s⟩) decode]
    simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
      h.stack, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, MemoryEffect.ranges,
      MemoryEffect.apply, charge, Machine.chargeGas, safeSub, enough, enabled, ↓reduceIte, Step.ofHalt]
    rfl
  refine Reach.next advance (k _ ⟨rfl, h.memory, ?_, by omega, h.world⟩)
  change s.machine.gasLeft - 3 = G - c'
  rw [h.gas, Nat.sub_sub, spent]

/-- Returning paid-for memory finishes with its exact bytes, unchanged gas and world. -/
theorem Sh.returnBytes {ctx : CallContext} {s : Frame.State} {W : World}
    {offset length : U256} {S : List U256} {m : Memory} {G c pc : Nat} {output : Bytes}
    (h : Sh W s (offset :: length :: S) m G c)
    (decode : HaltOp.At ctx.code pc .return_)
    (inside : memorySizeAfterAccess m.size offset.toNat length.toNat = m.size)
    (bytes : (m.read offset.toNat length.toNat).1 = output) :
    ∃ out, Nonempty (Frame.Run ⟨pc, ctx, s⟩ (.exit (.ok (.finished output out)))) ∧
      out.world = W ∧ out.machine.gasLeft = G - c := by
  let out := wordPost s S 0
  have paid : memorySizeAfterAccess s.machine.memory.size offset.toNat length.toNat =
      s.machine.memory.size := by rw [h.memory]; exact inside
  have ext : (s.machine.memory.read offset.toNat length.toNat).2 = s.machine.memory :=
    Memory.extend_eq_self paid
  have readBytes : (s.machine.memory.read offset.toNat length.toNat).1 = output := by
    rw [h.memory]
    exact bytes
  have noCharge : calculateMemoryGasCost
      (memorySizeAfterAccesses s.machine.memory.size [(offset.toNat, length.toNat)]) -
      calculateMemoryGasCost s.machine.memory.size = 0 := by
    simp only [memorySizeAfterAccesses, paid, Nat.sub_self]
  have halted : step ⟨pc, ctx, s⟩ = .ok (.exit (.finished output out)) := by
    have stack : s.machine.stack = offset :: length :: S := h.stack
    rw [step_of_halt (r := ⟨pc, ctx, s⟩) decode]
    simp only [HaltOp.step, Frame.Exit.catchHalt, Frame.State.popToNat, Frame.State.liftMachineValue,
      Frame.State.liftMachine, Frame.State.chargeGas, Machine.popToNat, Machine.pop, stack,
      Frame.State.withMachine, Machine.memoryExpansionCost, noCharge,
      Machine.chargeGas, safeSub, Nat.zero_le, Nat.sub_zero, bind, Except.bind, pure, Except.pure,
      Machine.readMemory, readBytes, ext, Except.map, wordPost, out, ↓reduceIte]
  exact ⟨out, ⟨.halt halted⟩, h.world, (Nat.sub_zero _).trans h.gas⟩

/-- The actual successful CALL resumption with an empty output window keeps the
checkpoint's paid memory and imports the child's world, full reply and unused gas. -/
theorem resumeCallSuccessNoCopy {ctx : CallContext} {child : Frame} {W : World}
    {S : List U256} {offset returnedGas : Nat} {output : Bytes}
    {meter : StateGasMeter} {sub : Substate} {trail : Trail}
    (fork : WalkRules ctx.block.fork)
    (stack : child.checkpoint.stack = S) (room : S.length < 1024) :
    ∃ resumed, resumeCaller ctx.block.rules child ⟨.call offset 0, false⟩
      (.ok (.success output returnedGas meter W sub trail)) = .ok resumed ∧
      Sh W resumed (1 :: S) child.checkpoint.memory (child.checkpoint.gasLeft + returnedGas) 0 ∧
      resumed.machine.returnData = output := by
  let pending : Pending := ⟨.call offset 0, false⟩
  let result : Frame.Result := .success output returnedGas meter W sub trail
  let saved := child.checkpoint
  let resumed := resumedState ctx.block.rules pending saved result
  have noStateGas : ctx.block.rules.stateGas = none := (forks_gas _ fork).2
  have fits : saved.machine.stack.length < 1024 := by
    change saved.stack.length < 1024
    rw [stack]
    exact room
  have settled := resume_success ctx.block.rules pending saved output returnedGas meter W sub trail
    fits (by rw [noStateGas]; intro impossible; cases impossible)
  have actual : resumeCaller ctx.block.rules child pending (.ok result) = .ok resumed := by
    simp only [resumeCaller, show resume ctx.block.rules pending child.checkpoint result = _ from settled]
    rfl
  refine ⟨resumed, actual, ?_, ?_⟩
  · dsimp only [resumed, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    refine ⟨?_, rfl, ?_, Nat.zero_le _, rfl⟩
    · change 1 :: saved.stack = 1 :: S
      rw [stack]
    · change saved.gasLeft + returnedGas = saved.gasLeft + returnedGas - 0
      rw [Nat.sub_zero]
  · dsimp only [resumed, resumedState, returnedMachine, absorbMeters]
    rw [noStateGas]
    rfl

/-- Continue a spawning frame with its actual entered child run and checked settlement. -/
theorem followSettledCall {r : Frame.Running} {child : Frame} {pending : Pending}
    {pc : Nat} {running : Frame.Running} {raw : Frame.Exit} {result : Frame.Result}
    {resumed : Frame.State} {last : Frame.Run.End}
    (spawn : step r = .ok (.spawn child pending pc)) (entered : enter child = .run running)
    (run : Frame.Run running (.exit (.ok raw))) (settled : settle child raw = .ok result)
    (restart : resumeCaller r.context.block.rules child pending (.ok result) = .ok resumed)
    (tail : Frame.Run ⟨pc, r.context, resumed⟩ last) :
    Nonempty (Frame.Run r last) := by
  have restartRaw : resumeCaller r.context.block.rules child pending
      (.ok raw >>= settle child) = .ok resumed := by
    change resumeCaller r.context.block.rules child pending (settle child raw) = .ok resumed
    rw [settled]
    exact restart
  exact ⟨.callRan spawn entered run restartRaw tail⟩

end Blanc.Lift
