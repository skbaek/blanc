import Blanc.Lift.GasReach
import Blanc.Lift.UniswapV4.PositionManager.Cert
import Blanc.Lift.Sound

/-!
# W12's first slice: the position manager's entry, forward, with its gas

The deployed position manager's runtime from pc `0`, entered with the calldata of a
`modifyLiquidities(bytes,uint256)` call (selector `0xdd46508f`), carried forward through Jaune's own
frame steps (`Blanc.Lift.Reach`) with its gas tracked **exactly**: the free-memory pointer's setup,
the length guard, the selector read, the thirty-seven comparisons of the dispatcher that miss, the
one that hits, and the jump into the function's body at pc `0x20c5`. The bounded form is the same
walk read through `GasExact.floor`.

Nothing here is a premise about outside code. What the walk assumes of the frame is the code, a
covered fork, an empty stack and memory at entry (a fresh frame), and the first word of call data.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.GasEntry

open Jaune Blanc.Lift

/-! ### Decoding, by kernel evaluation of the certified bytes -/

theorem dec_push {pc : Nat} {bs : Bytes} {hb : bs.length ≤ 32} {ctx : CallContext}
    (hc : ctx.code = code) (h : nextAt code pc (.push bs hb) = true) :
    NextOp.At ctx.code pc (.push bs hb) := hc ▸ getOp_of_nextAt h

theorem dec_plain {pc : Nat} {op : PlainOp} {ctx : CallContext}
    (hc : ctx.code = code) (h : nextAt code pc (.plain op) = true) :
    NextOp.At ctx.code pc (.plain op) := hc ▸ getOp_of_nextAt h

theorem dec_jump {pc : Nat} {j : JumpOp} {ctx : CallContext}
    (hc : ctx.code = code) (h : jumpAt code pc j = true) :
    ctx.code.getOp pc = some (.jump j) := hc ▸ getOp_of_jumpAt h

theorem jumpable_of {ctx : CallContext} {d : Nat} (hc : ctx.code = code)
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

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

theorem Sh.push {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (bs : Bytes) (hb : bs.length ≤ 32)
    (hdec : nextAt code pc (.push bs hb) = true) (hne : bs ≠ []) (hg : c + 3 ≤ G)
    (hr : S.length < 1024)
    (v : U256) (c' : Nat) (hv : bs.toU256 = v)
    (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + bs.length + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (step_push (r := ⟨pc, ctx, s⟩) (dec_push hc hdec) hne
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
  Reach.next (step_push0 (r := ⟨pc, ctx, s⟩) (dec_push hc hdec) hon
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
  Reach.next (step_binary (r := ⟨pc, ctx, s⟩) hf (dec_plain hc hdec) h.stack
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
  Reach.next (step_unary (r := ⟨pc, ctx, s⟩) hf (dec_plain hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) hr)
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega,
      by omega, h.world⟩)

theorem Sh.calldatasize {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .calldatasize) = true)
    (hg : c + 2 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' (ctx.calldata.length.toU256 :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (step_context (r := ⟨pc, ctx, s⟩) (op := .calldatasize) rfl (dec_plain hc hdec)
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega, h.world⟩)

theorem Sh.dup {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (n : Fin 16) {v : U256} (hv : S[n.val]? = some v)
    (hdec : nextAt code pc (.plain (.dup n)) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (v :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (step_dup (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) (by dsimp only; rw [h.stack]; exact hv)
      (by dsimp only; rw [h.gas]; unfold Gas.veryLow; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.veryLow; omega, by omega, h.world⟩)

theorem Sh.jumpdest {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : jumpAt code pc .jumpdest = true)
    (hg : c + 1 ≤ G) (c' : Nat) (hc' : c + 1 = c')
    (k : ∀ s', Sh W s' S m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (step_jumpdest (r := ⟨pc, ctx, s⟩) (dec_jump hc hdec)
      (by dsimp only; rw [h.gas]; unfold Gas.jumpdest; omega))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.jumpdest; omega, by omega, h.world⟩)

theorem Sh.jumpi_taken {pc : Nat} {s : Frame.State} {d w : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (d :: w :: S) m G c) (hc : ctx.code = code)
    (hdec : jumpAt code pc .jumpi = true) (hw : w ≠ 0) (hj : jumpdestOk code d.toNat = true)
    (hg : c + 10 ≤ G) (t c' : Nat) (ht : d.toNat = t) (hc' : c + 10 = c')
    (k : ∀ s', Sh W s' S m G c' → Reach ⟨t, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (step_jumpi_taken (r := ⟨pc, ctx, s⟩) (dec_jump hc hdec) h.stack hw
      (jumpable_of hc hj) (by dsimp only; rw [h.gas]; unfold Gas.high; omega))
    (ht ▸ k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.high; omega, by omega, h.world⟩)

theorem Sh.jumpi_fall {pc : Nat} {s : Frame.State} {d : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (d :: 0 :: S) m G c) (hc : ctx.code = code)
    (hdec : jumpAt code pc .jumpi = true) (hg : c + 10 ≤ G)
    (c' : Nat) (hc' : c + 10 = c')
    (k : ∀ s', Sh W s' S m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (step_jumpi_fall (r := ⟨pc, ctx, s⟩) (dec_jump hc hdec) h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.high; omega))
    (k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.high; omega, by omega, h.world⟩)

theorem Sh.jump {pc : Nat} {s : Frame.State} {d : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (d :: S) m G c) (hc : ctx.code = code)
    (hdec : jumpAt code pc .jump = true) (hj : jumpdestOk code d.toNat = true)
    (hg : c + 8 ≤ G) (t c' : Nat) (ht : d.toNat = t) (hc' : c + 8 = c')
    (k : ∀ s', Sh W s' S m G c' → Reach ⟨t, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (step_jump (r := ⟨pc, ctx, s⟩) (dec_jump hc hdec) h.stack (jumpable_of hc hj)
      (by dsimp only; rw [h.gas]; unfold Gas.mid; omega))
    (ht ▸ k _ ⟨rfl, h.memory, by dsimp only [wordPost]; rw [h.gas]; unfold Gas.mid; omega, by omega, h.world⟩)

theorem Sh.calldataload {pc : Nat} {s : Frame.State} {x : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (x :: S) m G c) (hc : ctx.code = code)
    (hdec : nextAt code pc (.plain .calldataload) = true) (hg : c + 3 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 3 = c')
    (k : ∀ s', Sh W s' (Bytes.toU256 (ctx.calldata.sliceD x.toNat 32 0) :: S) m G c' →
      Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (step_calldataload (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) h.stack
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
  Reach.next (step_shr (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) hon h.stack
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
  Reach.next (step_mstore (r := ⟨pc, ctx, s⟩) (c := k) (dec_plain hc hdec) h.stack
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
  Reach.next (step_shl (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) hon h.stack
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
  Reach.next (step_swap (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec)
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
  Reach.next (step_context (r := ⟨pc, ctx, s⟩) (op := .caller) rfl (dec_plain hc hdec)
      (by dsimp only; rw [h.gas]; unfold Gas.base; omega) (by dsimp only; rw [h.stack]; exact hr))
    (k _ ⟨by dsimp only [wordPost]; rw [h.stack], h.memory,
      by dsimp only [wordPost]; rw [h.gas]; unfold Gas.base; omega, by omega, h.world⟩)

theorem Sh.timestamp {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s S m G c) (hc : ctx.code = code) (hdec : nextAt code pc (.plain .timestamp) = true)
    (hg : c + 2 ≤ G) (hr : S.length < 1024)
    (c' : Nat) (hc' : c + 2 = c')
    (k : ∀ s', Sh W s' (ctx.block.timestamp :: S) m G c' → Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P :=
  Reach.next (step_context (r := ⟨pc, ctx, s⟩) (op := .timestamp) rfl (dec_plain hc hdec)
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
  Reach.next (step_context (r := ⟨pc, ctx, s⟩) (op := .gas) rfl (dec_plain hc hdec)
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
  Reach.next (step_mload (r := ⟨pc, ctx, s⟩) (c := 3) (dec_plain hc hdec) h.stack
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
  Reach.next (step_calldatacopy (r := ⟨pc, ctx, s⟩) (c := k) (dec_plain hc hdec) h.stack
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
  Reach.next (step_tload (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) hon h.stack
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
  Reach.next (step_tstore (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec) hon hst h.stack
      (by dsimp only; rw [h.gas]; unfold Gas.warmStorageReadCost; omega))
    (k _ ⟨rfl, h.memory,
      by
        show s.machine.gasLeft - Gas.warmStorageReadCost = G - c'
        rw [h.gas]; unfold Gas.warmStorageReadCost; omega,
      by omega, by rw [← h.world]; rfl⟩)

/-! ### The prologue: `mstore(0x40, 0x80)` and the length guard (pc `0` to `0x22`, 42 gas) -/

/-- The cost of the first `MSTORE`: three for the instruction, nine for three words of memory. -/
theorem mstore40_cost :
    Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses 0 [(64, 32)]) -
      calculateMemoryGasCost 0) = 12 := by decide

/-- The length guard's word: `iszero(lt(676, 4))`. -/
theorem guard_word : U256.eqCheck (U256.ltCheck (Nat.toU256 676) 4) 0 ≠ 0 := by
  decide +kernel

theorem jd22 : jumpdestOk code (0x22 : U256).toNat = true := by decide +kernel

/-- The free-memory pointer's word written into empty memory. -/
abbrev mem0 : Memory := Memory.empty.write (U256.toNat 0x40) (U256.toBytes 0x80)

theorem prologue {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (h : Sh W s [] Memory.empty G 0) (hcd : ctx.calldata.length = 676) (hg : 42 ≤ G)
    (k : ∀ s', Sh W s' [] mem0 G 42 → Reach ⟨0x22, ctx, s'⟩ P) :
    Reach ⟨0, ctx, s⟩ P := by
  refine h.push (pc := 0) hc [0x80] (by decide) (by decide +kernel) (by decide) (by omega) (by simp only [List.length_nil]; omega)
    (fun s1 h1 => ?_) (v := 0x80) (c' := 3) (hv := by decide) (hc' := rfl)
  refine h1.push (pc := 2) hc [0x40] (by decide) (by decide +kernel) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
    (fun s2 h2 => ?_) (v := 0x40) (c' := 6) (hv := by decide) (hc' := rfl)
  refine h2.mstore hc (pc := 4) (by decide +kernel) (k := 12) (by decide +kernel) (by omega)
    (fun s3 h3 => ?_) (c' := 18) (hc' := rfl)
  refine h3.push (pc := 5) hc [0x04] (by decide) (by decide +kernel) (by decide) (by omega) (by simp only [List.length_nil]; omega)
    (fun s4 h4 => ?_) (v := 4) (c' := 21) (hv := by decide) (hc' := rfl)
  refine h4.calldatasize hc (pc := 7) (by decide +kernel) (by omega) (by simp only [List.length_cons, List.length_nil]; omega) (fun s5 h5 => ?_)
    (c' := 23) (hc' := rfl)
  rw [hcd] at h5
  refine h5.binary hc (op := .lt) rfl (pc := 8) (by decide +kernel) (by omega) (by simp only [List.length_nil]; omega)
    (fun s6 h6 => ?_) (c' := 26) (hc' := rfl)
  refine h6.unary hc (op := .iszero) rfl (pc := 9) (by decide +kernel) (by omega) (by simp only [List.length_nil]; omega)
    (fun s7 h7 => ?_) (c' := 29) (hc' := rfl)
  refine h7.push (pc := 0xa) hc [0x00, 0x22] (by decide) (by decide +kernel) (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
    (fun s8 h8 => ?_) (v := 0x22) (c' := 32) (hv := by decide) (hc' := rfl)
  refine h8.jumpi_taken hc (pc := 0xd) (by decide +kernel) guard_word jd22
    (by omega) (fun s9 h9 => ?_) (t := 0x22) (c' := 42) (ht := by decide) (hc' := rfl)
  exact k s9 h9

/-! ### The dispatcher: a comparison that misses (`DUP1 PUSHn k EQ PUSH2 t JUMPI`, 22 gas) -/

/-- The five instructions of one comparison of the dispatcher decode at `pc`. -/
def roundOk (pc : Nat) (kb t : Bytes) : Bool :=
  if h : kb.length ≤ 32 ∧ t.length ≤ 32 then
    nextAt code pc (.plain (.dup 0)) && nextAt code (pc + 1) (.push kb h.1) &&
      nextAt code (pc + 1 + kb.length + 1) (.plain .eq) &&
      nextAt code (pc + 1 + kb.length + 1 + 1) (.push t h.2) &&
      jumpAt code (pc + 1 + kb.length + 1 + 1 + t.length + 1) .jumpi && !kb.isEmpty && !t.isEmpty
  else false

/-- The pc after a comparison. -/
def roundNext (pc : Nat) (kb t : Bytes) : Nat := pc + 1 + kb.length + 1 + 1 + t.length + 1 + 1

theorem round_miss {pc : Nat} {s : Frame.State} {sel : U256} {S : List U256} {m : Memory}
    {G c : Nat} (h : Sh W s (sel :: S) m G c) (hc : ctx.code = code) {kb t : Bytes}
    (hok : roundOk pc kb t = true) (hmiss : U256.eqCheck kb.toU256 sel = 0)
    (hg : c + 22 ≤ G) (hr : S.length + 3 < 1024)
    (k : ∀ s', Sh W s' (sel :: S) m G (c + 22) → Reach ⟨roundNext pc kb t, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  unfold roundOk at hok
  split at hok
  · rename_i hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hok
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, hk⟩, ht⟩ := hok
    refine h.dup hc 0 (v := sel) rfl h1 (by omega) (by simp only [List.length_cons]; omega)
      (c + 3) rfl fun s1 h1' => ?_
    refine h1'.push hc kb hl.1 h2 hk (by omega) (by simp only [List.length_cons]; omega)
      kb.toU256 (c + 6) rfl (by omega) fun s2 h2' => ?_
    refine h2'.binary hc (op := .eq) rfl h3 (by omega) (by simp only [List.length_cons]; omega)
      (c + 9) (by omega) fun s3 h3' => ?_
    refine (h3'.stack_eq (by rw [hmiss])).push hc t hl.2 h4 ht (by omega)
      (by simp only [List.length_cons]; omega) t.toU256 (c + 12) rfl (by omega) fun s4 h4' => ?_
    refine h4'.jumpi_fall hc h5 (by omega) (c + 22) (by omega) fun s5 h5' => ?_
    exact k s5 h5'
  · cases hok

/-- A run of comparisons that all miss `sel`. -/
def chainOk (sel : U256) : Nat → List (Bytes × Bytes) → Bool
  | _, [] => true
  | pc, (kb, t) :: L => roundOk pc kb t && (U256.eqCheck kb.toU256 sel == 0) &&
      chainOk sel (roundNext pc kb t) L

def chainEnd : Nat → List (Bytes × Bytes) → Nat
  | pc, [] => pc
  | pc, (kb, t) :: L => chainEnd (roundNext pc kb t) L

theorem chain_miss {sel : U256} {S : List U256} {m : Memory} {G : Nat} (hc : ctx.code = code)
    (hr : S.length + 3 < 1024) :
    ∀ (L : List (Bytes × Bytes)) (pc c : Nat) (s : Frame.State), chainOk sel pc L = true →
      Sh W s (sel :: S) m G c → c + 22 * L.length ≤ G →
      (∀ s', Sh W s' (sel :: S) m G (c + 22 * L.length) → Reach ⟨chainEnd pc L, ctx, s'⟩ P) →
      Reach ⟨pc, ctx, s⟩ P
  | [], pc, c, s, _, h, _, k => k s h
  | (kb, t) :: L, pc, c, s, hok, h, hg, k => by
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq] at hok
    obtain ⟨⟨hround, hmiss⟩, hrest⟩ := hok
    simp only [List.length_cons] at hg k
    refine round_miss h hc hround hmiss (by omega) hr fun s1 h1 => ?_
    exact chain_miss hc hr L _ (c + 22) s1 hrest h1 (by omega) fun s2 h2 =>
      k s2 (by rw [show c + 22 * (L.length + 1) = c + 22 + 22 * L.length by omega]; exact h2)

/-- The thirty-six comparisons before `modifyLiquidities`', from pc `0x28` to `0x1b3`. -/
def missed : List (Bytes × Bytes) := [
  ([0x2a, 0x3e, 0x3a], [0x02, 0x90]),
  ([0x01, 0xff, 0xc9, 0xa7], [0x02, 0x8b]),
  ([0x05, 0xc1, 0xee, 0x20], [0x02, 0x86]),
  ([0x06, 0xfd, 0xde, 0x03], [0x02, 0x81]),
  ([0x08, 0x18, 0x12, 0xfc], [0x02, 0x7c]),
  ([0x09, 0x5e, 0xa7, 0xb3], [0x02, 0x77]),
  ([0x0f, 0x57, 0x30, 0xf1], [0x02, 0x72]),
  ([0x12, 0x26, 0x1e, 0xe7], [0x02, 0x6d]),
  ([0x16, 0xa2, 0x41, 0x31], [0x02, 0x68]),
  ([0x1e, 0xfe, 0xed, 0x33], [0x02, 0x63]),
  ([0x23, 0xb8, 0x72, 0xdd], [0x02, 0x5e]),
  ([0x2b, 0x67, 0xb5, 0x70], [0x02, 0x59]),
  ([0x2b, 0x92, 0x61, 0xde], [0x02, 0x54]),
  ([0x36, 0x44, 0xe5, 0x15], [0x02, 0x4f]),
  ([0x3a, 0xea, 0x60, 0xf0], [0x02, 0x4a]),
  ([0x42, 0x84, 0x2e, 0x0e], [0x02, 0x45]),
  ([0x47, 0x67, 0x56, 0x5f], [0x02, 0x40]),
  ([0x4a, 0xa4, 0xa4, 0xfc], [0x02, 0x3b]),
  ([0x4a, 0xfe, 0x39, 0x3c], [0x02, 0x36]),
  ([0x50, 0x2e, 0x1a, 0x16], [0x02, 0x31]),
  ([0x5a, 0x9d, 0x7a, 0x68], [0x02, 0x2c]),
  ([0x63, 0x52, 0x21, 0x1e], [0x02, 0x27]),
  ([0x70, 0xa0, 0x82, 0x31], [0x02, 0x22]),
  ([0x75, 0x79, 0x4a, 0x3c], [0x02, 0x1d]),
  ([0x7b, 0xa0, 0x3a, 0xad], [0x02, 0x18]),
  ([0x86, 0xb6, 0xbe, 0x7d], [0x02, 0x13]),
  ([0x89, 0x09, 0x7a, 0x6a], [0x02, 0x0e]),
  ([0x91, 0xdd, 0x73, 0x46], [0x02, 0x09]),
  ([0x95, 0xd8, 0x9b, 0x41], [0x02, 0x04]),
  ([0xa2, 0x2c, 0xb4, 0x65], [0x01, 0xff]),
  ([0xac, 0x96, 0x50, 0xd8], [0x01, 0xfa]),
  ([0xad, 0x0b, 0x27, 0xfb], [0x01, 0xf5]),
  ([0xb8, 0x8d, 0x4f, 0xde], [0x01, 0xf0]),
  ([0xc8, 0x7b, 0x56, 0xdd], [0x01, 0xeb]),
  ([0xd7, 0x37, 0xd0, 0xc7], [0x01, 0xe6]),
  ([0xdc, 0x4c, 0x90, 0xd3], [0x01, 0xe1])
]

/-- `modifyLiquidities(bytes,uint256)`. -/
def selML : U256 := 0xdd46508f

theorem missed_ok : chainOk selML 0x28 missed = true := by decide +kernel

theorem missed_end : chainEnd 0x28 missed = 0x1b3 := by decide +kernel

theorem missed_length : missed.length = 36 := rfl

/-! ### The selector read, the hit, and the jump into the body (pc `0x22` to `0x20c5`) -/

/-- **The selector word**: the first four bytes of the call data, read as the dispatcher reads
them, are `modifyLiquidities`'. A premise on the call data alone. -/
def SelectorIs (cd : Bytes) : Prop :=
  Bytes.toU256 (cd.sliceD (U256.toNat 0) 32 0) >>> (U256.toNat 0xe0) = selML

theorem eq_hit : U256.eqCheck (Bytes.toU256 [0xdd, 0x46, 0x50, 0x8f]) selML ≠ 0 := by
  decide +kernel

theorem jd1dc : jumpdestOk code (0x1dc : U256).toNat = true := by decide +kernel

theorem jd20c5 : jumpdestOk code (0x20c5 : U256).toNat = true := by decide +kernel

/-- The selector read (pc `0x22` to `0x28`, 12 gas): `JUMPDEST PUSH0 CALLDATALOAD PUSH1 0xe0 SHR`. -/
theorem selector_read {s : Frame.State} {m : Memory} {G c : Nat} (hc : ctx.code = code)
    (hf : ctx.block.fork ∈ Blanc.Chain.forks) (hsel : SelectorIs ctx.calldata)
    (h : Sh W s [] m G c) (hg : c + 12 ≤ G)
    (k : ∀ s', Sh W s' [selML] m G (c + 12) → Reach ⟨0x28, ctx, s'⟩ P) :
    Reach ⟨0x22, ctx, s⟩ P := by
  have hop := forks_opcodes _ hf
  refine h.jumpdest hc (pc := 0x22) (by decide +kernel) (by omega) (c + 1) rfl fun s1 h1 => ?_
  refine h1.push0 hc (pc := 0x23) (by decide) (by decide +kernel) hop.1 (by omega)
    (by simp only [List.length_nil]; omega) (c + 3) rfl fun s2 h2 => ?_
  refine h2.calldataload hc (pc := 0x24) (by decide +kernel) (by omega)
    (by simp only [List.length_nil]; omega) (c + 6) rfl fun s3 h3 => ?_
  refine h3.push hc (pc := 0x25) [0xe0] (by decide) (by decide +kernel) (by decide) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) 0xe0 (c + 9) (by decide +kernel) rfl
    fun s4 h4 => ?_
  refine h4.shr hc (pc := 0x27) (by decide +kernel) hop.2 (by omega)
    (by simp only [List.length_nil]; omega) (c + 12) rfl fun s5 h5 => ?_
  exact k s5 (h5.stack_eq (by rw [← hsel]))

/-- The hit (pc `0x1b3` to `0x1dc`, 22 gas). -/
theorem hit {s : Frame.State} {m : Memory} {G c : Nat} (hc : ctx.code = code)
    (h : Sh W s [selML] m G c) (hg : c + 22 ≤ G)
    (k : ∀ s', Sh W s' [selML] m G (c + 22) → Reach ⟨0x1dc, ctx, s'⟩ P) :
    Reach ⟨0x1b3, ctx, s⟩ P := by
  refine h.dup hc 0 (v := selML) rfl (pc := 0x1b3) (by decide +kernel) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) (c + 3) rfl fun s7 h7 => ?_
  refine h7.push hc (pc := 0x1b4) [0xdd, 0x46, 0x50, 0x8f] (by decide) (by decide +kernel)
    (by decide) (by omega) (by simp only [List.length_cons, List.length_nil]; omega)
    (Bytes.toU256 [0xdd, 0x46, 0x50, 0x8f]) (c + 6) rfl rfl fun s8 h8 => ?_
  refine h8.binary hc (op := .eq) rfl (pc := 0x1b9) (by decide +kernel) (by omega)
    (by simp only [List.length_cons, List.length_nil]; omega) (c + 9) rfl fun s9 h9 => ?_
  refine h9.push hc (pc := 0x1ba) [0x01, 0xdc] (by decide) (by decide +kernel) (by decide)
    (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x1dc (c + 12)
    (by decide +kernel) rfl fun s10 h10 => ?_
  exact h10.jumpi_taken hc (pc := 0x1bd) (by decide +kernel) eq_hit jd1dc (by omega) 0x1dc
    (c + 22) (by decide +kernel) rfl k

/-- The trampoline (pc `0x1dc` to `0x20c5`, 12 gas): `JUMPDEST PUSH2 0x20c5 JUMP`. -/
theorem trampoline {s : Frame.State} {m : Memory} {G c : Nat} (hc : ctx.code = code)
    (h : Sh W s [selML] m G c) (hg : c + 12 ≤ G)
    (k : ∀ s', Sh W s' [selML] m G (c + 12) → Reach ⟨0x20c5, ctx, s'⟩ P) :
    Reach ⟨0x1dc, ctx, s⟩ P := by
  refine h.jumpdest hc (pc := 0x1dc) (by decide +kernel) (by omega) (c + 1) rfl
    fun s12 h12 => ?_
  refine h12.push hc (pc := 0x1dd) [0x20, 0xc5] (by decide) (by decide +kernel) (by decide)
    (by omega) (by simp only [List.length_cons, List.length_nil]; omega) 0x20c5 (c + 4)
    (by decide +kernel) rfl fun s13 h13 => ?_
  exact h13.jump hc (pc := 0x1e0) (by decide +kernel) jd20c5 (by omega) 0x20c5 (c + 12)
    (by decide +kernel) rfl k

/-- **From pc `0` to the body of `modifyLiquidities` at `0x20c5`, exactly 880 gas.** A fresh
frame of the deployed position manager (empty stack and memory), under a covered fork, with
676 bytes of call data whose selector is `modifyLiquidities`', and at least `880` gas, reaches
pc `0x20c5` with the selector on the stack, the free-memory pointer written, and exactly
`G − 880` gas left: 42 for the prologue, 12 for the selector read, 22 for each of the thirty-six
comparisons that miss and the one that hits, and 12 for the trampoline. -/
theorem entry_exact {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : ctx.block.fork ∈ Blanc.Chain.forks) (hcd : ctx.calldata.length = 676)
    (hsel : SelectorIs ctx.calldata) (h : Sh W s [] Memory.empty G 0) (hg : 880 ≤ G) :
    Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x20c5 ∧ r.context = ctx ∧ Sh W r.state [selML] mem0 G 880 := by
  refine prologue hc h hcd (by omega) fun s1 h1 => ?_
  refine selector_read hc hf hsel h1 (by omega) fun s2 h2 => ?_
  refine chain_miss (S := []) hc (by simp only [List.length_nil]; omega) missed 0x28 (42 + 12) s2
    missed_ok h2 (by rw [missed_length]; omega) fun s3 h3 => ?_
  rw [missed_end, missed_length] at *
  refine hit hc h3 (by omega) fun s4 h4 => ?_
  refine trampoline hc h4 (by omega) fun s5 h5 => ?_
  exact Reach.here ⟨rfl, rfl, h5⟩

/-- **The bounded reading** of the same walk: at least `G − 880` gas left at the body. -/
theorem entry_floor {s : Frame.State} {G : Nat} (hc : ctx.code = code)
    (hf : ctx.block.fork ∈ Blanc.Chain.forks) (hcd : ctx.calldata.length = 676)
    (hsel : SelectorIs ctx.calldata) (h : Sh W s [] Memory.empty G 0) (hg : 880 ≤ G) :
    Reach ⟨0, ctx, s⟩ fun r => r.pc = 0x20c5 ∧ GasFloor G 880 r :=
  (entry_exact hc hf hcd hsel h hg).mono fun _ hr => ⟨hr.1, Nat.le_of_eq hr.2.2.gas.symm, hr.2.2.le⟩

end Blanc.Lift.UniswapV4.PositionManager.GasEntry
