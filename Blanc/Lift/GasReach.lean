import Jaune.FrameRun.Basic
import Jaune.GasFacts
import Blanc.Chain.History
import Jaune.SymbolicPush
import Jaune.MessageCall.KeccakFacts

/-!
# Forward reach with a gas floor (W12's first slice, contract-neutral)

The lifting theorem (`Blanc/Lift/Sound.lean`) reads a run that **stops** back into the certified
program; it cannot say that a run with enough gas gets anywhere, since an out-of-gas halt does not
stop in its sense. A gas figure (F5's `Lp.GasFigure`) is the converse: with at least so much gas
the frame reaches a point. This module states that converse directly over Jaune's own frame runs,
with no synthetic tree and no exact kernel:

* `Reach r P`: some prefix of the frame run from `r` (Jaune's `Frame.Run.Prefix`) ends at a
  running frame satisfying `P`, and makes no call on the way (`CallFree`: every step goes on in
  the frame), so a walk keeps what calls its stretches made: none. `Reach.here` and
  `Reach.next` build it one own step at a time; `Reach.trans` composes two stretches;
  `Reach.any` forgets that it makes no call (`ReachAny`, what a walk across a call gives).
* The gas is carried as a **floor** (`GasFloor g c s`: at least `g − c` left, the bounded form) or
  as an **equation** (`GasExact g c s`: exactly `g − c` left, the exact form). Both are predicates
  on the state the reach ends at; the walk that builds them is the same.
* The child's grant at a `CALL` with no value: `childGas_ge` bounds it from below by
  `except64th` of the floor, which is monotone (`except64th_mono`); `childGas_eq` is the exact
  grant. Both are facts about Jaune's `MessageCall.gasCostAndChildGas`.
* A `CALL` with no value, forward (`Forward.step_call`): with its seven operands, a callee whose
  code is not a delegation designator, depth left and gas for the access and the extension, the
  step spawns the child with the message and checkpoint stated (`callCheckpoint`); the access
  price is at most the cold one (`accessCost_le_cold`).
* `WalkRules f`: the fork rules the walks use, taken as a premise rather than a list of forks
  (Prague's schedule with no state gas, `forks_gas`; `PUSH0`, the shifts, transient storage and
  EIP-2929 access, `forks_opcodes`, `forks_access`; `SSTORE` by net metering with the stipend
  sentry, `forks_sstore`; `MCOPY`; precompiles only at low addresses).
* Storage and hashing, forward: `Forward.step_sload` (the access costs the warm price or the cold
  one, and nothing else of the frame a walk carries changes), `Forward.step_sstore` (the charge
  is at most `22100`, `sstoreCost_le`: a cold slot set from zero; the world is `sstoreWorld`),
  and `Forward.step_keccak256` (the digest of the range, `Bytes.keccak`).
-/

namespace Blanc.Lift

open Jaune

/-! ### Reach -/

/-- **A run that makes no call**: every step it takes goes on in its own frame (`next`), and it
stops or halts. What such a run tried is its own instructions alone (`CallView.calls_tried_callFree`). -/
def CallFree {r : Frame.Running} {e : Frame.Run.End} : Frame.Run r e → Prop
  | .stop _ => True
  | .halt _ => True
  | .next _ rest => CallFree rest
  | .callDone .. | .callRan .. | .callDoneEnd .. | .callRanEnd .. => False

theorem CallFree.append {r s : Frame.Running} {e : Frame.Run.End} (p : Frame.Run.Prefix r s)
    (t : Frame.Run s e) (hp : CallFree p) (ht : CallFree t) : CallFree (Frame.Run.append p t) := by
  cases p with
  | stop => rw [Frame.Run.stop_append]; exact ht
  | next h rest =>
    rw [Frame.Run.append]
    exact CallFree.append rest t hp ht
  | callDone => exact hp.elim
  | callRan => exact hp.elim
termination_by sizeOf p

/-- A prefix of the frame run from `r` to `s` that makes no call. -/
abbrev CallFreePrefix (r s : Frame.Running) : Type := {p : Frame.Run.Prefix r s // CallFree p}

/-- Some prefix of the frame run from `r` ends at a running frame satisfying `P`, and makes no
call on the way: every step of it goes on in the frame (`CallFreePrefix`). -/
def Reach (r : Frame.Running) (P : Frame.Running → Prop) : Prop :=
  ∃ s, Nonempty (CallFreePrefix r s) ∧ P s

/-- **Some prefix of the frame run from `r` ends at a running frame satisfying `P`**, calls
allowed on the way: what a walk across a call it follows gives (`Reach` before it kept that its
prefix makes no call). -/
def ReachAny (r : Frame.Running) (P : Frame.Running → Prop) : Prop :=
  ∃ s, Nonempty (Frame.Run.Prefix r s) ∧ P s

/-- `ReachAny` is, by definition, exactly what `Reach` meant before it kept that its prefix makes
no call. -/
theorem reachAny_eq_oldReach (r : Frame.Running) (P : Frame.Running → Prop) :
    ReachAny r P = (∃ s, Nonempty (Frame.Run.Prefix r s) ∧ P s) := rfl

/-- `Reach`, plainly: some prefix of the frame run from `r` that makes no call ends at a running
frame satisfying `P`. -/
theorem reach_eq_callFree (r : Frame.Running) (P : Frame.Running → Prop) :
    Reach r P = (∃ s, ∃ p : Frame.Run.Prefix r s, CallFree p ∧ P s) := by
  apply propext
  constructor
  · rintro ⟨s, ⟨p, hp⟩, hs⟩
    exact ⟨s, p, hp, hs⟩
  · rintro ⟨s, p, hp, hs⟩
    exact ⟨s, ⟨⟨p, hp⟩⟩, hs⟩

/-- Forgetting that the prefix makes no call. -/
theorem Reach.any {r : Frame.Running} {P : Frame.Running → Prop} (h : Reach r P) :
    ReachAny r P := by
  obtain ⟨s, ⟨p⟩, hs⟩ := h
  exact ⟨s, ⟨p.1⟩, hs⟩

/-- A walk followed by a stretch that may call. -/
theorem Reach.transAny {r : Frame.Running} {P Q : Frame.Running → Prop} (h : Reach r P)
    (k : ∀ s, P s → ReachAny s Q) : ReachAny r Q := by
  obtain ⟨m, ⟨p⟩, hm⟩ := h
  obtain ⟨e, ⟨q⟩, he⟩ := k m hm
  exact ⟨e, ⟨Frame.Run.append p.1 q⟩, he⟩

/-- A walk to points from which a stretch that may call goes on. -/
theorem ReachAny.of_reach {r : Frame.Running} {P : Frame.Running → Prop}
    (h : Reach r fun s => ReachAny s P) : ReachAny r P :=
  h.transAny fun _ k => k

theorem ReachAny.mono {r : Frame.Running} {P Q : Frame.Running → Prop} (h : ReachAny r P)
    (hPQ : ∀ s, P s → Q s) : ReachAny r Q := by
  obtain ⟨e, p, he⟩ := h
  exact ⟨e, p, hPQ e he⟩

theorem ReachAny.trans {r : Frame.Running} {P Q : Frame.Running → Prop} (h : ReachAny r P)
    (k : ∀ s, P s → ReachAny s Q) : ReachAny r Q := by
  obtain ⟨m, ⟨p⟩, hm⟩ := h
  obtain ⟨e, ⟨q⟩, he⟩ := k m hm
  exact ⟨e, ⟨Frame.Run.append p q⟩, he⟩

theorem Reach.here {r : Frame.Running} {P : Frame.Running → Prop} (h : P r) : Reach r P :=
  ⟨r, ⟨⟨.stop r, trivial⟩⟩, h⟩

/-- One own step that goes on in the same frame. -/
theorem Reach.next {r : Frame.Running} {P : Frame.Running → Prop} {pc : Nat} {s : Frame.State}
    (h : step r = .ok (.next pc s)) (rest : Reach ⟨pc, r.context, s⟩ P) : Reach r P := by
  obtain ⟨e, ⟨p⟩, he⟩ := rest
  exact ⟨e, ⟨⟨.next h p.1, p.2⟩⟩, he⟩

theorem Reach.mono {r : Frame.Running} {P Q : Frame.Running → Prop} (h : Reach r P)
    (hPQ : ∀ s, P s → Q s) : Reach r Q := by
  obtain ⟨e, p, he⟩ := h
  exact ⟨e, p, hPQ e he⟩

/-- Two stretches compose. -/
theorem Reach.trans {r : Frame.Running} {P Q : Frame.Running → Prop} (h : Reach r P)
    (k : ∀ s, P s → Reach s Q) : Reach r Q := by
  obtain ⟨m, ⟨p⟩, hm⟩ := h
  obtain ⟨e, ⟨q⟩, he⟩ := k m hm
  exact ⟨e, ⟨⟨Frame.Run.append p.1 q.1, CallFree.append p.1 q.1 p.2 q.2⟩⟩, he⟩


/-! ### One own step, forward, by family

Each lemma computes Jaune's `step` on a running frame whose decoded instruction is of one family,
with the operands on the stack and the gas for its charge: the frame goes on at the next program
counter in the state the family's step makes. They are the forward counterparts of the safety
kernel's per-step facts (`Blanc/Lift/StepFacts.lean`), which read a step that happened; they
live in `Blanc.Lift.Forward`, since the kernel's facts hold the bare names (`step_push`, …) and
a module may import both. -/

/-- A word or shuffle result: the stack replaced and the charge paid. -/
def wordPost (s : Frame.State) (stack : List U256) (c : Nat) : Frame.State :=
  { s with machine := { s.machine with stack := stack, gasLeft := s.machine.gasLeft - c } }

theorem Forward.step_push {r : Frame.Running} {bs : Bytes} {hb : bs.length ≤ 32}
    (hdec : NextOp.At r.context.code r.pc (.push bs hb)) (hne : bs ≠ [])
    (hg : Gas.veryLow ≤ r.state.machine.gasLeft) (hr : r.state.machine.stack.length < 1024) :
    step r = .ok (.next (r.pc + bs.length + 1)
      (wordPost r.state (bs.toU256 :: r.state.machine.stack) Gas.veryLow)) := by
  have hc : SymbolicPush.cost bs = Gas.veryLow := by
    simp only [SymbolicPush.cost, hne, ↓reduceIte]
  rw [step_of_next hdec, SymbolicPush.step_success r bs hb (hc ▸ hg) hr (.inl hne)]
  simp only [SymbolicPush.post, wordPost, hc]

theorem Forward.step_binary {r : Frame.Running} {op : PlainOp} {f : U256 → U256 → U256} {c : Nat}
    (hf : PlainOp.family op = .word (WordRow.binary f c))
    (hdec : NextOp.At r.context.code r.pc (.plain op))
    {x y : U256} {rest : List U256} (hs : r.state.machine.stack = x :: y :: rest)
    (hg : c ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state (f x y :: rest) c)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, hf, Family.step, WordRow.step,
    WordRow.binary, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr]
  rfl

/-- Execute a three-operand word instruction with its row's gas charge. -/
theorem Forward.step_ternary {r : Frame.Running} {op : PlainOp}
    {f : U256 → U256 → U256 → U256} {c : Nat}
    (hf : PlainOp.family op = .word (WordRow.ternary f c))
    (hdec : NextOp.At r.context.code r.pc (.plain op))
    {x y z : U256} {rest : List U256} (hs : r.state.machine.stack = x :: y :: z :: rest)
    (hg : c ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state (f x y z :: rest) c)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, hf, Family.step, WordRow.step,
    WordRow.ternary, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, Machine.chargeGas,
    safeSub, Step.ofHalt, hg, Machine.push, hr]
  rfl

theorem Forward.step_unary {r : Frame.Running} {op : PlainOp} {f : U256 → U256} {c : Nat}
    (hf : PlainOp.family op = .word (WordRow.unary f c))
    (hdec : NextOp.At r.context.code r.pc (.plain op))
    {x : U256} {rest : List U256} (hs : r.state.machine.stack = x :: rest)
    (hg : c ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state (f x :: rest) c)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, hf, Family.step, WordRow.step,
    WordRow.unary, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, Frame.State.withMachine, Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr]
  rfl

/-- A context read (`CALLDATASIZE`, `CALLER`, `GAS`, …): it pushes what it reads of the frame,
the gas left read after its own charge. -/
theorem Forward.step_context {r : Frame.Running} {op : PlainOp} {read : Word.View → U256} {c : Nat}
    (hf : PlainOp.family op = .word (WordRow.context c read))
    (hdec : NextOp.At r.context.code r.pc (.plain op))
    (hg : c ≤ r.state.machine.gasLeft) (hr : r.state.machine.stack.length < 1024) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state
      (read ⟨⟨r.pc, r.context⟩, r.state.machine.memory.size, r.state.machine.returnData,
        r.state.machine.gasLeft - c⟩ :: r.state.machine.stack) c)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, hf, Family.step, WordRow.step,
    WordRow.context, Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr]
  rfl

theorem Forward.step_dup {r : Frame.Running} {n : Fin 16} {v : U256}
    (hdec : NextOp.At r.context.code r.pc (.plain (.dup n)))
    (hv : r.state.machine.stack[n.val]? = some v)
    (hg : Gas.veryLow ≤ r.state.machine.gasLeft) (hr : r.state.machine.stack.length < 1024) :
    step r = .ok (.next (r.pc + 1)
      (wordPost r.state (v :: r.state.machine.stack) Gas.veryLow)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    ShuffleRow.step, Shuffle.step, Frame.State.liftMachine, NextOp.size, ite_true, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hv, hr]
  rfl

theorem Forward.step_jumpdest {r : Frame.Running}
    (hdec : r.context.code.getOp r.pc = some (.jump .jumpdest))
    (hg : Gas.jumpdest ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state r.state.machine.stack Gas.jumpdest)) := by
  unfold step
  rw [show r.getOp = some (.jump .jumpdest) from hdec]
  simp only [JumpOp.step, JumpOp.stepCore, bind, Except.bind, Frame.State.withMachine, Frame.State.chargeGas,
    Frame.State.liftMachine, Machine.chargeGas, safeSub, hg, ↓reduceIte, Step.ofJump]
  rfl

/-- A `JUMPI` whose condition is not zero, to a jump destination. -/
theorem Forward.step_jumpi_taken {r : Frame.Running}
    (hdec : r.context.code.getOp r.pc = some (.jump .jumpi))
    {d w : U256} {rest : List U256} (hs : r.state.machine.stack = d :: w :: rest) (hw : w ≠ 0)
    (hj : jumpable r.context.code d.toNat = true) (hg : Gas.high ≤ r.state.machine.gasLeft) :
    step r = .ok (.next d.toNat (wordPost r.state rest Gas.high)) := by
  unfold step
  rw [show r.getOp = some (.jump .jumpi) from hdec]
  simp only [JumpOp.step, JumpOp.stepCore, bind, Except.bind, Frame.State.pop,
    Frame.State.liftMachineValue, Frame.State.withMachine, Machine.pop, hs, Frame.State.chargeGas, Frame.State.liftMachine,
    Machine.chargeGas, safeSub, hg, ↓reduceIte, hw, hj, Except.assert, Step.ofJump]
  rfl

/-- A `JUMPI` whose condition is zero falls through. -/
theorem Forward.step_jumpi_fall {r : Frame.Running}
    (hdec : r.context.code.getOp r.pc = some (.jump .jumpi))
    {d : U256} {rest : List U256} (hs : r.state.machine.stack = d :: 0 :: rest)
    (hg : Gas.high ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state rest Gas.high)) := by
  unfold step
  rw [show r.getOp = some (.jump .jumpi) from hdec]
  simp only [JumpOp.step, JumpOp.stepCore, bind, Except.bind, Frame.State.pop,
    Frame.State.liftMachineValue, Frame.State.withMachine, Machine.pop, hs, Frame.State.chargeGas, Frame.State.liftMachine,
    Machine.chargeGas, safeSub, hg, ↓reduceIte, Step.ofJump]
  rfl

theorem Forward.step_jump {r : Frame.Running}
    (hdec : r.context.code.getOp r.pc = some (.jump .jump))
    {d : U256} {rest : List U256} (hs : r.state.machine.stack = d :: rest)
    (hj : jumpable r.context.code d.toNat = true) (hg : Gas.mid ≤ r.state.machine.gasLeft) :
    step r = .ok (.next d.toNat (wordPost r.state rest Gas.mid)) := by
  unfold step
  rw [show r.getOp = some (.jump .jump) from hdec]
  simp only [JumpOp.step, JumpOp.stepCore, bind, Except.bind, Frame.State.pop,
    Frame.State.liftMachineValue, Frame.State.withMachine, Machine.pop, hs, Frame.State.chargeGas, Frame.State.liftMachine,
    Machine.chargeGas, safeSub, hg, ↓reduceIte, hj, Except.assert, Step.ofJump]
  rfl


theorem Forward.step_push0 {r : Frame.Running} {hb : ([] : Bytes).length ≤ 32}
    (hdec : NextOp.At r.context.code r.pc (.push [] hb))
    (hon : r.context.block.rules.opcodes.push0 = true)
    (hg : Gas.base ≤ r.state.machine.gasLeft) (hr : r.state.machine.stack.length < 1024) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state (0 :: r.state.machine.stack) Gas.base)) := by
  rw [step_of_next hdec, SymbolicPush.step_success r [] hb hg hr (.inr hon)]
  rfl

/-- `SHR` (available from Constantinople): the second word shifted right by the first. -/
theorem Forward.step_shr {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .shr))
    (hon : r.context.block.rules.opcodes.shifts = true)
    {x y : U256} {rest : List U256} (hs : r.state.machine.stack = x :: y :: rest)
    (hg : Gas.veryLow ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state ((y >>> x.toNat) :: rest) Gas.veryLow)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.binary, Frame.State.liftMachine, NextOp.size, hon, Machine.popWords,
    Machine.pop, hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine,
    Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr, ↓reduceIte]
  rfl

/-- `SAR`, forward: the arithmetic shift of the second word by the first. -/
theorem Forward.step_sar {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .sar))
    (hon : r.context.block.rules.opcodes.shifts = true)
    {x y : U256} {rest : List U256} (hs : r.state.machine.stack = x :: y :: rest)
    (hg : Gas.veryLow ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1)
      (wordPost r.state (U256.arithmeticShiftRight y x.toNat :: rest) Gas.veryLow)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.binary, Frame.State.liftMachine, NextOp.size, hon, Machine.popWords,
    Machine.pop, hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine,
    Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr, ↓reduceIte]
  rfl

/-- `CALLDATALOAD`: the 32 bytes of call data at the offset, zero-filled. -/
theorem Forward.step_calldataload {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .calldataload))
    {x : U256} {rest : List U256} (hs : r.state.machine.stack = x :: rest)
    (hg : Gas.veryLow ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state
      (Bytes.toU256 (r.context.calldata.sliceD x.toNat 32 0) :: rest) Gas.veryLow)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, Machine.pop, hs, bind,
    Except.bind, Frame.State.withMachine, Machine.chargeGas, safeSub, Step.ofHalt,
    hg, Machine.push, hr]
  rfl

/-- `MSTORE`: the word is written, the charge is the base price and the extension. -/
theorem Forward.step_mstore {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .mstore))
    {i y : U256} {rest : List U256} (hs : r.state.machine.stack = i :: y :: rest) {c : Nat}
    (hc : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses r.state.machine.memory.size [(i.toNat, 32)]) -
        calculateMemoryGasCost r.state.machine.memory.size) = c)
    (hg : c ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) { r.state with machine := { r.state.machine with
      stack := rest, gasLeft := r.state.machine.gasLeft - c,
      memory := r.state.machine.memory.write i.toNat y.toBytes } }) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, MemoryEffect.ranges,
    MemoryEffect.apply, Machine.memoryExpansionCost, hc, Machine.chargeGas, safeSub, hg, ↓reduceIte,
    Step.ofHalt]

/-- `SHL` (available from Constantinople): the second word shifted left by the first. -/
theorem Forward.step_shl {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .shl))
    (hon : r.context.block.rules.opcodes.shifts = true)
    {x y : U256} {rest : List U256} (hs : r.state.machine.stack = x :: y :: rest)
    (hg : Gas.veryLow ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state ((y <<< x.toNat) :: rest) Gas.veryLow)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    WordRow.binary, Frame.State.liftMachine, NextOp.size, hon, Machine.popWords,
    Machine.pop, hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine,
    Machine.chargeGas, safeSub, Step.ofHalt, hg, Machine.push, hr, ↓reduceIte]
  rfl

/-- `SWAP1`–`SWAP16`: the top word exchanged with the one `n + 1` below it. -/
theorem Forward.step_swap {r : Frame.Running} {n : Fin 16} {S' : List U256}
    (hdec : NextOp.At r.context.code r.pc (.plain (.swap n)))
    (hsw : Jaune.List.swap r.state.machine.stack n.val = some S')
    (hg : Gas.veryLow ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state S' Gas.veryLow)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    ShuffleRow.step, Shuffle.step, Frame.State.liftMachine, NextOp.size, ite_true, bind,
    Except.bind, Machine.chargeGas, safeSub, Step.ofHalt, hg, hsw]
  rfl

/-- `POP`: the top word dropped. -/
theorem Forward.step_pop {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .pop))
    {x : U256} {rest : List U256} (hs : r.state.machine.stack = x :: rest)
    (hg : Gas.base ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state rest Gas.base)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, WordRow.step,
    Frame.State.liftMachine, NextOp.size, ite_true, Machine.popWords, Machine.pop, hs, bind,
    Except.bind, pure, Except.pure, Frame.State.withMachine, Machine.chargeGas, safeSub,
    Step.ofHalt, hg]
  rfl

/-- `MLOAD`: the word at the offset, the memory extended over it; the charge is the base price
and the extension. -/
theorem Forward.step_mload {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .mload))
    {i : U256} {rest : List U256} (hs : r.state.machine.stack = i :: rest) {c : Nat}
    (hc : Gas.veryLow + (calculateMemoryGasCost
      (memorySizeAfterAccesses r.state.machine.memory.size [(i.toNat, 32)]) -
        calculateMemoryGasCost r.state.machine.memory.size) = c)
    (hg : c ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1) { r.state with machine := { r.state.machine with
      stack := Bytes.toU256 (Array.sliceD r.state.machine.memory.data i.toNat 32 0) :: rest,
      gasLeft := r.state.machine.gasLeft - c,
      memory := r.state.machine.memory.extend i.toNat 32 } }) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, Frame.State.withMachine, MemoryEffect.ranges,
    MemoryEffect.apply, Memory.read, Machine.memoryExpansionCost, hc, Machine.chargeGas, safeSub,
    hg, ↓reduceIte, Machine.push, hr, Step.ofHalt]

/-- `CALLDATACOPY`: the call data's bytes written, zero-filled; the charge is the base price, the
per-word price and the extension. -/
theorem Forward.step_calldatacopy {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .calldatacopy))
    {d o n : U256} {rest : List U256} (hs : r.state.machine.stack = d :: o :: n :: rest) {c : Nat}
    (hc : Gas.veryLow + Gas.copy * ceilDiv n.toNat 32 + (calculateMemoryGasCost
      (memorySizeAfterAccesses r.state.machine.memory.size [(d.toNat, n.toNat)]) -
        calculateMemoryGasCost r.state.machine.memory.size) = c)
    (hg : c ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) { r.state with machine := { r.state.machine with
      stack := rest, gasLeft := r.state.machine.gasLeft - c,
      memory := r.state.machine.memory.write d.toNat
        (r.context.calldata.sliceD o.toNat n.toNat 0) } }) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, MemoryEffect.ranges,
    MemoryEffect.apply, Machine.memoryExpansionCost, hc, Machine.chargeGas, safeSub, hg, ↓reduceIte,
    Step.ofHalt]

/-- Perform an in-bounds `RETURNDATACOPY` with its exact base, per-word and expansion charges. -/
theorem Forward.step_returndatacopy {r : Frame.Running}
    (decode : NextOp.At r.context.code r.pc (.plain .returndatacopy))
    {d o n : U256} {rest : List U256} (stack : r.state.machine.stack = d :: o :: n :: rest)
    (within : o.toNat + n.toNat ≤ r.state.machine.returnData.length) {charge : Nat}
    (cost : Gas.veryLow + Gas.returnDataCopy * ceilDiv n.toNat 32 +
      (calculateMemoryGasCost (memorySizeAfterAccesses r.state.machine.memory.size [(d.toNat, n.toNat)]) -
        calculateMemoryGasCost r.state.machine.memory.size) = charge)
    (enough : charge ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) { r.state with machine := { r.state.machine with
      stack := rest, gasLeft := r.state.machine.gasLeft - charge,
      memory := r.state.machine.memory.write d.toNat (r.state.machine.returnData.sliceD o.toNat n.toNat 0) } }) := by
  rw [step_of_next decode]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
    stack, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, MemoryEffect.ranges,
    MemoryEffect.apply, Machine.memoryExpansionCost, cost, Machine.chargeGas, safeSub, enough,
    ite_eq_right (Nat.not_lt.mpr within), ↓reduceIte, Step.ofHalt]

/-- `TLOAD` (available from Cancun): the recipient's transient word at the key, at the warm
price; nothing outside the machine changes. -/
theorem Forward.step_tload {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .tload))
    (hon : r.context.block.rules.opcodes.transient = true)
    {k : U256} {rest : List U256} (hs : r.state.machine.stack = k :: rest)
    (hg : Gas.warmStorageReadCost ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state
      ((r.state.world.transientStorage.getD r.context.recipient .empty).get k :: rest)
      Gas.warmStorageReadCost)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
    Frame.State.liftRead, Frame.State.readView, Frame.State.applyReadTouch, NextOp.size, hon,
    Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hg, ↓reduceIte,
    Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
  rfl

/-- A read inside the memory leaves it as it was. -/
theorem Memory.extend_eq_self {m : Memory} {i n : Nat}
    (h : memorySizeAfterAccess m.size i n = m.size) : m.extend i n = m := by
  obtain ⟨data, size, wf⟩ := m
  simp only [Memory.extend] at h ⊢
  congr

private theorem popList_prefix {m : Machine} {topics rest : List U256}
    (stack : m.stack = topics ++ rest) :
    m.popList topics.length = .ok (topics, { m with stack := rest }) := by
  cases h : m.popList topics.length with
  | error e =>
    rcases e with ⟨err, stopped⟩
    obtain ⟨_, short, _⟩ := InstructionStep.popList_eq_error h
    rw [stack, List.length_append] at short
    omega
  | ok out =>
    rcases out with ⟨words, next⟩
    obtain ⟨suffix, stack', length, rfl⟩ := InstructionStep.popList_eq_ok h
    obtain ⟨rfl, rfl⟩ := List.append_inj (stack'.symm.trans stack) length
    rfl

/-- A log from memory that has already been paid for. The emitted data and topics are exactly
the ones supplied to the machine instruction. -/
theorem Forward.step_log_paid {r : Frame.Running} {n : Fin 5}
    (hdec : NextOp.At r.context.code r.pc (.plain (.log n)))
    (notStatic : r.context.isStatic = false)
    {i sz : U256} {topics rest : List U256} (hs : r.state.machine.stack = i :: sz :: topics ++ rest)
    (count : topics.length = n.val)
    (paid : memorySizeAfterAccess r.state.machine.memory.size i.toNat sz.toNat = r.state.machine.memory.size)
    {c : Nat} (cost : Gas.log + Gas.logData * sz.toNat + Gas.logTopic * n.val = c)
    (hg : c ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) ((wordPost r.state rest c).addLog
      ⟨r.context.recipient, topics, Array.sliceD r.state.machine.memory.data i.toNat sz.toNat 0⟩)) := by
  let afterOffset := { r.state.machine with stack := sz :: topics ++ rest }
  let afterSize := { r.state.machine with stack := topics ++ rest }
  let afterTopics := { r.state.machine with stack := rest }
  let charged := { afterTopics with gasLeft := r.state.machine.gasLeft - c }
  have popOffset : r.state.machine.popToNat = .ok (i.toNat, afterOffset) := by
    unfold Machine.popToNat Machine.pop
    rw [hs]
    rfl
  have popSize : afterOffset.popToNat = .ok (sz.toNat, afterSize) := rfl
  have popTopics : afterSize.popList n.val = .ok (topics, afterTopics) := by
    rw [← count]
    exact popList_prefix (m := afterSize) rfl
  have charge : afterTopics.chargeGas (({ topics := n } : LogRow).cost afterTopics i.toNat sz.toNat) =
      .ok charged := by
    unfold LogRow.cost Machine.memoryExpansionCost
    change afterTopics.chargeGas (Gas.log + Gas.logData * sz.toNat + Gas.logTopic * n.val +
      (calculateMemoryGasCost (memorySizeAfterAccesses r.state.machine.memory.size [(i.toNat, sz.toNat)]) -
        calculateMemoryGasCost r.state.machine.memory.size)) = .ok charged
    simp only [memorySizeAfterAccesses, paid, Nat.sub_self, Nat.add_zero, cost]
    exact InstructionStep.chargeGas_of_le hg
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, NextOp.size,
    Frame.State.liftLog, LogRow.step, bind, Except.bind, popOffset, popSize, popTopics, charge,
    notStatic, Bool.not_false, Except.assert, ↓reduceIte]
  have readBack : charged.readMemory i.toNat sz.toNat =
      (Array.sliceD r.state.machine.memory.data i.toNat sz.toNat 0, charged) := by
    unfold Machine.readMemory Memory.read
    rw [show charged.memory = r.state.machine.memory from rfl, Memory.extend_eq_self paid]
  rw [readBack]
  rfl

/-- A world with one transient word of `a` written. -/
def tstoreWorld (W : World) (a : Address) (k v : U256) : World :=
  { W with transientStorage := W.transientStorage.setStorageValue a k v }

/-- The state a `TSTORE` makes: the charge paid, the two words popped, the recipient's transient
word written. -/
def tstorePost (s : Frame.State) (a : Address) (k v : U256) (rest : List U256) : Frame.State :=
  (wordPost s rest Gas.warmStorageReadCost).setTransientValue a k v

/-- `TSTORE` (available from Cancun) in a frame that is not static: the recipient's transient
word written, at the warm price. -/
theorem Forward.step_tstore {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .tstore))
    (hon : r.context.block.rules.opcodes.transient = true)
    (hst : r.context.isStatic = false)
    {k v : U256} {rest : List U256} (hs : r.state.machine.stack = k :: v :: rest)
    (hg : Gas.warmStorageReadCost ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) (tstorePost r.state r.context.recipient k v rest)) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    TstoreRow.step, TstoreRow.ofRules, Frame.State.liftStore, Frame.State.applyStoreTouch,
    NextOp.size, hon, hst, Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub,
    hg, ↓reduceIte, Step.ofHalt, Bool.not_true, Bool.and_false, Bool.false_eq_true]
  rfl

/-! ### Storage and hashing, forward -/

/-- `SLOAD` under EIP-2929 access: the recipient's storage word at the key is pushed, for the warm
price when the key is in the accessed set and the cold price otherwise; the stack, the memory and
the world are otherwise as they were (the key is warmed, which no later step of a walk that prices
every access cold reads). -/
theorem Forward.step_sload {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .sload))
    (hacc : r.context.block.rules.access = .eip2929)
    {k : U256} {rest : List U256} (hs : r.state.machine.stack = k :: rest)
    (hg : Gas.coldSloadCost ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    ∃ s' acc, (acc = Gas.warmStorageReadCost ∨ acc = Gas.coldSloadCost) ∧
      step r = .ok (.next (r.pc + 1) s') ∧
      s'.machine.stack = (Jaune.State.get r.state.world.state r.context.recipient).storage.get k
        :: rest ∧
      s'.machine.memory = r.state.machine.memory ∧
      s'.machine.gasLeft = r.state.machine.gasLeft - acc ∧ s'.world = r.state.world := by
  have hwarm : Gas.warmStorageReadCost ≤ r.state.machine.gasLeft :=
    Nat.le_trans (by decide) hg
  rw [step_of_next hdec]
  by_cases hk : ((r.context.recipient, k) : Address × U256) ∈ r.state.accessedStorageKeys
  · refine ⟨?s, Gas.warmStorageReadCost, .inl rfl, ?h1, ?h2⟩
    case h1 =>
      simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
        ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
        Frame.State.liftRead, Frame.State.readView, NextOp.size, hacc, hk,
        Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hwarm, ↓reduceIte,
        Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
      rfl
    case h2 => exact ⟨rfl, rfl, rfl, rfl⟩
  · refine ⟨?t, Gas.coldSloadCost, .inr rfl, ?h1, ?h2⟩
    case h1 =>
      simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
        ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
        Frame.State.liftRead, Frame.State.readView, NextOp.size, hacc, hk,
        Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hg, ↓reduceIte,
        Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
      rfl
    case h2 => exact ⟨rfl, rfl, rfl, rfl⟩

/-- Under Prague's schedule and EIP-2929 access an `SSTORE` costs at most `22100`: the cold
surcharge and the price of setting a clear slot. -/
theorem sstoreCost_le (isCold : Bool) (n o c : U256) :
    sstoreRegimeGasCost istanbulSstore .eip2929 (if isCold then Gas.coldSloadCost else 0) n o c ≤
      22100 := by
  unfold sstoreRegimeGasCost
  dsimp only [istanbulSstore]
  unfold Gas.sstoreSetGas Gas.sstoreResetGas Gas.warmStorageReadCost Gas.coldSloadCost
  cases isCold <;> simp only [↓reduceIte, Bool.false_eq_true] <;> split_ifs <;> omega

/-- A world with one storage word of `a` written, as `SSTORE` writes it. -/
def sstoreWorld (W : World) (a : Address) (k v : U256) : World :=
  { W with state := W.state.setStorageValue a k v, storageWrites := W.storageWrites.insert (a, k) }

/-- `SSTORE` in a frame that is not static, under a covered fork's rules (no state gas, EIP-2929
access, net metering with the stipend sentry), with at least `22100` gas: the recipient's storage
word is written, for a price of at most `22100` (the worst case: a cold slot set from zero); the
refund counter is not read by a walk. -/
theorem Forward.step_sstore {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .sstore))
    (hsg : r.context.block.rules.stateGas = none)
    (hacc : r.context.block.rules.access = .eip2929)
    (hss : r.context.block.rules.sstore = istanbulSstore)
    (hst : r.context.isStatic = false)
    {k v : U256} {rest : List U256} (hs : r.state.machine.stack = k :: v :: rest)
    (hg : 22100 ≤ r.state.machine.gasLeft) :
    ∃ s' cost, cost ≤ 22100 ∧ step r = .ok (.next (r.pc + 1) s') ∧
      s'.machine.stack = rest ∧ s'.machine.memory = r.state.machine.memory ∧
      s'.machine.gasLeft = r.state.machine.gasLeft - cost ∧
      s'.world = sstoreWorld r.state.world r.context.recipient k v := by
  rw [step_of_next hdec]
  have hcost := sstoreCost_le
    (decide ((r.context.recipient, k) ∉ r.state.accessedStorageKeys)) v
    (r.state.originalStorageValue r.context.tx.originalState r.context.recipient k)
    (r.state.storageValue r.context.recipient k)
  have hC := Nat.le_trans hcost hg
  have hsentry : ¬ r.state.machine.gasLeft < Gas.callStipend + 1 := by
    unfold Gas.callStipend
    omega
  refine ⟨?s, _, hcost, ?h1, ?h2⟩
  case h1 =>
    simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
      SstoreRow.step, SstoreRow.ofRules, Frame.State.liftStore, Frame.State.slotView, hsg, hacc,
      hss, hst, NextOp.size, Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub,
      ↓reduceIte, Step.ofHalt, Bool.true_and, Bool.false_eq_true, Bool.not_false,
      Bool.and_false, show istanbulSstore.stipendSentry = true from rfl,
      show istanbulSstore.netMetering = true from rfl, Machine.creditStateGasRefund, Nat.zero_min, Nat.add_zero,
      Nat.sub_zero, hsentry, hC, Machine.chargeStateGas, Nat.zero_le]
    rfl
  case h2 =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Frame.State.applyStoreTouch_machine]
    · rw [Frame.State.applyStoreTouch_machine]
    · rw [Frame.State.applyStoreTouch_machine]
    · cases decide ((r.context.recipient, k) ∉ r.state.accessedStorageKeys) <;> rfl

/-- `KECCAK256`: the digest of the memory range is pushed and the memory extended over it; the
charge is the base price, the per-word price and the extension. -/
theorem Forward.step_keccak256 {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.plain .keccak256))
    {i n : U256} {rest : List U256} (hs : r.state.machine.stack = i :: n :: rest) {c : Nat}
    (hc : Gas.keccak256 + Gas.keccak256Word * ceilDiv n.toNat 32 + (calculateMemoryGasCost
      (memorySizeAfterAccesses r.state.machine.memory.size [(i.toNat, n.toNat)]) -
        calculateMemoryGasCost r.state.machine.memory.size) = c)
    (hg : c ≤ r.state.machine.gasLeft) (hr : rest.length < 1024) :
    step r = .ok (.next (r.pc + 1) { r.state with machine := { r.state.machine with
      stack := (r.state.machine.memory.read i.toNat n.toNat).1.keccak :: rest,
      gasLeft := r.state.machine.gasLeft - c,
      memory := r.state.machine.memory.extend i.toNat n.toNat } }) := by
  rw [step_of_next hdec]
  simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
    MemoryRow.step, Frame.State.liftMachine, NextOp.size, Machine.popWords, Machine.pop,
    hs, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, MemoryEffect.ranges,
    MemoryEffect.apply_digest, Memory.read, Machine.memoryExpansionCost, hc, Machine.chargeGas,
    safeSub, hg, ↓reduceIte, Machine.push, hr, Step.ofHalt]

/-! ### The two gas invariants -/

/-- The bounded form: at least `g − c` gas left. -/
def GasFloor (g c : Nat) (s : Frame.Running) : Prop := g - c ≤ s.state.gasLeft ∧ c ≤ g

/-- The exact form: exactly `g − c` gas left. -/
def GasExact (g c : Nat) (s : Frame.Running) : Prop := s.state.gasLeft = g - c ∧ c ≤ g

theorem GasExact.floor {g c : Nat} {s : Frame.Running} (h : GasExact g c s) : GasFloor g c s :=
  ⟨Nat.le_of_eq h.1.symm, h.2⟩

/-! ### The child's grant -/

theorem except64th_mono {a b : Nat} (h : a ≤ b) : except64th a ≤ except64th b := by
  unfold except64th
  omega

/-- **The exact grant** of a call with no value whose requested gas covers what is left. -/
theorem childGas_eq {gas gasLeft memoryCost extraGas cs : Nat}
    (hcover : gasLeft ≤ gas) (hpay : extraGas + memoryCost ≤ gasLeft) :
    (MessageCall.gasCostAndChildGas 0 gas gasLeft memoryCost extraGas cs).2 =
      except64th (gasLeft - memoryCost - extraGas) := by
  have hle : except64th (gasLeft - memoryCost - extraGas) ≤ gas := by
    unfold except64th
    omega
  simp only [MessageCall.gasCostAndChildGas, ↓reduceIte, Nat.not_lt.mpr hpay,
    Nat.min_eq_right hle, Nat.add_zero]

/-- **The bounded grant**: with at least `L` left and `L` covering the call's own costs from
above (`mem ≤ memUpper`, `extra ≤ extraUpper`), the child gets at least
`except64th (L − memUpper − extraUpper)`. -/
theorem childGas_ge {gas gasLeft memoryCost extraGas cs L memUpper extraUpper : Nat}
    (hcover : gasLeft ≤ gas) (hfloor : L ≤ gasLeft) (hmem : memoryCost ≤ memUpper)
    (hextra : extraGas ≤ extraUpper) (hpay : extraUpper + memUpper ≤ L) :
    except64th (L - memUpper - extraUpper) ≤
      (MessageCall.gasCostAndChildGas 0 gas gasLeft memoryCost extraGas cs).2 := by
  rw [childGas_eq hcover (by omega)]
  exact except64th_mono (by omega)

/-! ### A `CALL` with no value, forward -/

/-- With a callee whose code is not a delegation designator (EIP-7702), the nested code access
resolves to the callee's own code, at no charge and with nothing more warmed. -/
theorem accessDelegation_of_none (rules : ForkRules) (s : Frame.State) (a : Address)
    (h : getDelegatedCodeAddress (s.code a) = none) :
    ForkRules.accessDelegation rules s a = ⟨false, a, s.code a, 0, s⟩ := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · simp only [h]
  · rfl

/-- A call with no value that can pay its access and extension can pay its whole charge. -/
theorem callCost_le {gas gasLeft memoryCost extraGas cs : Nat}
    (hpay : extraGas + memoryCost ≤ gasLeft) :
    (MessageCall.gasCostAndChildGas 0 gas gasLeft memoryCost extraGas cs).1 + memoryCost ≤
      gasLeft := by
  have hle : min gas (except64th (gasLeft - memoryCost - extraGas)) ≤
      gasLeft - memoryCost - extraGas :=
    Nat.le_trans (Nat.min_le_right _ _) (by unfold except64th; omega)
  simp only [MessageCall.gasCostAndChildGas, ↓reduceIte, Nat.not_lt.mpr hpay]
  omega

/-- The two components of the charge of a call with no value whose requested gas covers what is
left: all but one sixty-fourth of what is left after the extension and the access goes to the
child, and the caller pays that and the access. -/
theorem callQuote_eq {gas gasLeft memoryCost extraGas cs : Nat}
    (hcover : gasLeft ≤ gas) (hpay : extraGas + memoryCost ≤ gasLeft) :
    MessageCall.gasCostAndChildGas 0 gas gasLeft memoryCost extraGas cs =
      (except64th (gasLeft - memoryCost - extraGas) + extraGas,
        except64th (gasLeft - memoryCost - extraGas)) := by
  have hle : except64th (gasLeft - memoryCost - extraGas) ≤ gas := by
    unfold except64th
    omega
  simp only [MessageCall.gasCostAndChildGas, ↓reduceIte, Nat.not_lt.mpr hpay,
    Nat.min_eq_right hle, Nat.add_zero]

/-- The caller of a `CALL` while its child runs: the seven operands popped, the charge paid, the
memory extended over both windows, the callee warm, the return data cleared. -/
def callCheckpoint (s : Frame.State) (callee : Address) (rest : List U256) (cost : Nat)
    (ranges : List (Nat × Nat)) : Frame.State :=
  { s with
    machine := { s.machine with stack := rest, gasLeft := s.machine.gasLeft - cost,
                                memory := s.machine.memory.extends ranges, returnData := [] }
    substate := s.substate.addAccessedAddress callee }

/-- **A `CALL` with no value opens its child.** Under a fork with no state gas and EIP-2929
access, with the seven operands on the stack, a callee whose code is not a delegation designator,
depth left, and gas for the access and the extension: the step spawns the child, whose message
and checkpoint are these. `cost` and `grant` are the two components of Jaune's
`MessageCall.gasCostAndChildGas` (`callQuote_eq` gives them when the requested gas covers what is
left). No balance premise: no value moves. -/
theorem Forward.step_call {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.message .call))
    (hsg : r.context.block.rules.stateGas = none)
    (hacc : r.context.block.rules.access = .eip2929)
    {gas callee inI inS outI outS : U256} {rest : List U256}
    (hs : r.state.machine.stack = gas :: callee :: 0 :: inI :: inS :: outI :: outS :: rest)
    (hnd : getDelegatedCodeAddress (r.state.code callee.toAddress) = none)
    (hdepth : r.context.depthLeft ≠ 0)
    {ext : Nat} (hext : calculateMemoryGasCost (memorySizeAfterAccesses r.state.machine.memory.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) -
        calculateMemoryGasCost r.state.machine.memory.size = ext)
    (hpay : r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses + ext ≤
      r.state.machine.gasLeft)
    {cost grant : Nat}
    (hq : MessageCall.gasCostAndChildGas 0 gas.toNat r.state.machine.gasLeft ext
      (r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses) =
        (cost, grant)) :
    step r = .ok (.spawn
      ⟨callMessage r.context grant 0 r.context.recipient callee.toAddress callee.toAddress true false
        (Array.sliceD r.state.machine.memory.data inI.toNat inS.toNat 0)
        (r.state.code callee.toAddress) false,
        callCheckpoint r.state callee.toAddress rest (cost + ext)
          [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]⟩
      ⟨.call outI.toNat outS.toNat, false⟩ (r.pc + 1)) := by
  have e1 : cost = (MessageCall.gasCostAndChildGas 0 gas.toNat r.state.machine.gasLeft ext
      (r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses)).1 := by
    rw [hq]
  have e2 : grant = (MessageCall.gasCostAndChildGas 0 gas.toNat r.state.machine.gasLeft ext
      (r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses)).2 := by
    rw [hq]
  subst e1 e2
  clear hq
  obtain ⟨pc, ctx, ⟨⟨stk, mem, gl, sg, rd⟩, w, sub, tr⟩⟩ := r
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.accessedAddresses] at hdec hsg hacc hs hnd hdepth hext hpay ⊢
  subst hs
  have hcost := callCost_le (gas := gas.toNat) (cs := Gas.callStipend) hpay
  have hbal : ∀ b : U256, ¬ b < 0 := fun b h => by
    have := U256.lt_iff_toNat_lt_toNat.mp h
    rw [U256.toNat_zero] at this
    omega
  have hd : ∀ m : Machine, ForkRules.accessDelegation ctx.block.rules
      (Frame.State.addAccessedAddress ⟨m, w, sub, tr⟩ callee.toAddress) callee.toAddress =
        ⟨false, callee.toAddress, Frame.State.code ⟨m, w, sub, tr⟩ callee.toAddress, 0,
          Frame.State.addAccessedAddress ⟨m, w, sub, tr⟩ callee.toAddress⟩ :=
    fun m => accessDelegation_of_none _ _ _ hnd
  rw [step_of_next hdec]
  simp only [NextOp.step, MessageOp.step, hsg, hacc, MessageOp.Outcome.ofExcept,
    MessageOp.Outcome.toStep, NextOp.size, Frame.State.pop, Frame.State.popToAddress,
    Frame.State.popToNat, Frame.State.liftMachineValue, Machine.pop, Machine.popToAddress,
    Machine.popToNat, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, hd]
  simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
    Frame.State.addAccessedAddress, Frame.State.withSubstate, Machine.memoryExpansionCost, hext,
    U256.toNat_zero, or_true, ↓reduceIte, Nat.add_zero, Frame.State.chargeGas,
    Frame.State.liftMachine, Machine.chargeGas, safeSub, hcost, Frame.State.withMachine,
    Except.assert, hbal, prepareCall.step, hdepth]
  rfl

/-- A six-operand `STATICCALL` opens a zero-value static child under EIP-2929
when depth and gas suffice and the target has no delegation designator.
The supplied memory extension and gas quote determine the caller checkpoint. -/
theorem Forward.step_staticcall {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.message .staticcall))
    (hsg : r.context.block.rules.stateGas = none)
    (hacc : r.context.block.rules.access = .eip2929)
    {gas callee inI inS outI outS : U256} {rest : List U256}
    (hs : r.state.machine.stack = gas :: callee :: inI :: inS :: outI :: outS :: rest)
    (hnd : getDelegatedCodeAddress (r.state.code callee.toAddress) = none)
    (hdepth : r.context.depthLeft ≠ 0)
    {ext : Nat} (hext : calculateMemoryGasCost (memorySizeAfterAccesses r.state.machine.memory.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) -
        calculateMemoryGasCost r.state.machine.memory.size = ext)
    (hpay : r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses + ext ≤
      r.state.machine.gasLeft)
    {cost grant : Nat}
    (hq : MessageCall.gasCostAndChildGas 0 gas.toNat r.state.machine.gasLeft ext
      (r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses) =
        (cost, grant)) :
    step r = .ok (.spawn
      ⟨callMessage r.context grant 0 r.context.recipient callee.toAddress callee.toAddress true true
        (Array.sliceD r.state.machine.memory.data inI.toNat inS.toNat 0)
        (r.state.code callee.toAddress) false,
        callCheckpoint r.state callee.toAddress rest (cost + ext)
          [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]⟩
      ⟨.call outI.toNat outS.toNat, false⟩ (r.pc + 1)) := by
  have e1 : cost = (MessageCall.gasCostAndChildGas 0 gas.toNat r.state.machine.gasLeft ext
      (r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses)).1 := by
    rw [hq]
  have e2 : grant = (MessageCall.gasCostAndChildGas 0 gas.toNat r.state.machine.gasLeft ext
      (r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses)).2 := by
    rw [hq]
  subst e1 e2
  clear hq
  obtain ⟨pc, ctx, ⟨⟨stk, mem, gl, sg, rd⟩, w, sub, tr⟩⟩ := r
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.accessedAddresses] at hdec hsg hacc hs hnd hdepth hext hpay ⊢
  subst hs
  have hcost := callCost_le (gas := gas.toNat) (cs := Gas.callStipend) hpay
  have hd : ∀ m : Machine, ForkRules.accessDelegation ctx.block.rules
      (Frame.State.addAccessedAddress ⟨m, w, sub, tr⟩ callee.toAddress) callee.toAddress =
        ⟨false, callee.toAddress, Frame.State.code ⟨m, w, sub, tr⟩ callee.toAddress, 0,
          Frame.State.addAccessedAddress ⟨m, w, sub, tr⟩ callee.toAddress⟩ :=
    fun m => accessDelegation_of_none _ _ _ hnd
  rw [step_of_next hdec]
  simp only [NextOp.step, MessageOp.step, hsg, hacc, MessageOp.Outcome.ofExcept,
    MessageOp.Outcome.toStep, NextOp.size, Frame.State.pop, Frame.State.popToAddress,
    Frame.State.popToNat, Frame.State.liftMachineValue, Machine.pop, Machine.popToAddress,
    Machine.popToNat, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, hd]
  simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
    Frame.State.addAccessedAddress, Frame.State.withSubstate, Machine.memoryExpansionCost, hext,
    Nat.add_zero, Frame.State.chargeGas,
    Frame.State.liftMachine, Machine.chargeGas, safeSub, hcost, Frame.State.withMachine,
    prepareCall.step, hdepth]
  rfl

/-! ### The fork rules the walks use -/

/-- **The fork rules the gas walks use.** A walk is stated for any fork with these rules, never
for a list of forks; a contract's own fork list discharges them (for the Uniswap v4 manager,
`Blanc.V4.managerForks`). The rules: Prague's gas schedule and no state gas; `PUSH0`, the shifts,
transient storage and `MCOPY`; EIP-2929 access; `SSTORE` by net metering with the stipend sentry;
and precompiles only at addresses up to `0x100`. -/
structure WalkRules (f : Fork) : Prop where
  gas : (Fork.ruleSet f).gas = pragueGasSchedule
  noStateGas : (Fork.ruleSet f).stateGas = none
  push0 : (Fork.ruleSet f).opcodes.push0 = true
  shifts : (Fork.ruleSet f).opcodes.shifts = true
  transient : (Fork.ruleSet f).opcodes.transient = true
  mcopy : (Fork.ruleSet f).opcodes.mcopy = true
  access : (Fork.ruleSet f).access = .eip2929
  sstore : (Fork.ruleSet f).sstore = istanbulSstore
  precompilesLow : ∀ a ∈ (Fork.ruleSet f).precompiles, a.toNat ≤ 0x100

/-- Under the walks' rules a fork charges by Prague's schedule and has no state gas. -/
theorem forks_gas : ∀ f, WalkRules f →
    (Fork.ruleSet f).gas = pragueGasSchedule ∧ (Fork.ruleSet f).stateGas = none :=
  fun _ h => ⟨h.gas, h.noStateGas⟩

/-- Under the walks' rules a fork has `PUSH0` and the shifts. -/
theorem forks_opcodes : ∀ f, WalkRules f →
    (Fork.ruleSet f).opcodes.push0 = true ∧ (Fork.ruleSet f).opcodes.shifts = true :=
  fun _ h => ⟨h.push0, h.shifts⟩

/-- Under the walks' rules a fork has transient storage and EIP-2929 access. -/
theorem forks_access : ∀ f, WalkRules f →
    (Fork.ruleSet f).opcodes.transient = true ∧ (Fork.ruleSet f).access = .eip2929 :=
  fun _ h => ⟨h.transient, h.access⟩

/-- Under the walks' rules a fork prices `SSTORE` by net metering with the stipend sentry. -/
theorem forks_sstore : ∀ f, WalkRules f → (Fork.ruleSet f).sstore = istanbulSstore :=
  fun _ h => h.sstore

/-- Under the walks' rules an address above `0x100` is not a precompile. -/
theorem WalkRules.not_precompile {f : Fork} (h : WalkRules f) {a : Address} (ha : 0x100 < a.toNat) :
    ¬ (Fork.ruleSet f).isPrecompile a :=
  fun hp => absurd (h.precompilesLow a hp) (Nat.not_le_of_gt ha)

/-- Under Prague's schedule an account access costs at most the cold price, `2600`. -/
theorem accessCost_le_cold (x : Address) (a : AddressSet) :
    pragueGasSchedule.accessCost x a ≤ 2600 := by
  unfold GasSchedule.accessCost
  split <;> decide

end Blanc.Lift
