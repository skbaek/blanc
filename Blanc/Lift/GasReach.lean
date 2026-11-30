import Jaune.FrameRun.Basic
import Jaune.GasFacts
import Blanc.Chain.History
import Jaune.SymbolicPush

/-!
# Forward reach with a gas floor (W12's first slice, contract-neutral)

The lifting theorem (`Blanc/Lift/Sound.lean`) reads a run that **stops** back into the certified
program; it cannot say that a run with enough gas gets anywhere, since an out-of-gas halt does not
stop in its sense. A gas figure (F5's `Lp.GasFigure`) is the converse: with at least so much gas
the frame reaches a point. This module states that converse directly over Jaune's own frame runs,
with no synthetic tree and no exact kernel:

* `Reach r P`: some prefix of the frame run from `r` (Jaune's `Frame.Run.Prefix`) ends at a
  running frame satisfying `P`. `Reach.here` and `Reach.next` build it one own step at a time;
  `Reach.trans` composes two stretches.
* The gas is carried as a **floor** (`GasFloor g c s`: at least `g − c` left, the bounded form) or
  as an **equation** (`GasExact g c s`: exactly `g − c` left, the exact form). Both are predicates
  on the state the reach ends at; the walk that builds them is the same.
* The child's grant at a `CALL` with no value: `childGas_ge` bounds it from below by
  `except64th` of the floor, which is monotone (`except64th_mono`); `childGas_eq` is the exact
  grant. Both are facts about Jaune's `MessageCall.gasCostAndChildGas`.
* `forks_gas`: the five covered forks charge by one schedule (`pragueGasSchedule`) with no state
  gas, decided over `Blanc.Chain.forks`; a figure for one is a figure for all five.
-/

namespace Blanc.Lift

open Jaune

/-! ### Reach -/

/-- Some prefix of the frame run from `r` ends at a running frame satisfying `P`. -/
def Reach (r : Frame.Running) (P : Frame.Running → Prop) : Prop :=
  ∃ s, Nonempty (Frame.Run.Prefix r s) ∧ P s

theorem Reach.here {r : Frame.Running} {P : Frame.Running → Prop} (h : P r) : Reach r P :=
  ⟨r, ⟨.stop r⟩, h⟩

/-- One own step that goes on in the same frame. -/
theorem Reach.next {r : Frame.Running} {P : Frame.Running → Prop} {pc : Nat} {s : Frame.State}
    (h : step r = .ok (.next pc s)) (rest : Reach ⟨pc, r.context, s⟩ P) : Reach r P := by
  obtain ⟨e, ⟨p⟩, he⟩ := rest
  exact ⟨e, ⟨.next h p⟩, he⟩

theorem Reach.mono {r : Frame.Running} {P Q : Frame.Running → Prop} (h : Reach r P)
    (hPQ : ∀ s, P s → Q s) : Reach r Q := by
  obtain ⟨e, p, he⟩ := h
  exact ⟨e, p, hPQ e he⟩

/-- Two stretches compose. -/
theorem Reach.trans {r : Frame.Running} {P Q : Frame.Running → Prop} (h : Reach r P)
    (k : ∀ s, P s → Reach s Q) : Reach r Q := by
  obtain ⟨m, ⟨p⟩, hm⟩ := h
  obtain ⟨e, ⟨q⟩, he⟩ := k m hm
  exact ⟨e, ⟨Frame.Run.append p q⟩, he⟩


/-! ### One own step, forward, by family

Each lemma computes Jaune's `step` on a running frame whose decoded instruction is of one family,
with the operands on the stack and the gas for its charge: the frame goes on at the next program
counter in the state the family's step makes. They are the forward counterparts of the safety
kernel's per-step facts (`Blanc/Lift/StepFacts.lean`), which read a step that happened. -/

/-- A word or shuffle result: the stack replaced and the charge paid. -/
def wordPost (s : Frame.State) (stack : List U256) (c : Nat) : Frame.State :=
  { s with machine := { s.machine with stack := stack, gasLeft := s.machine.gasLeft - c } }

theorem step_push {r : Frame.Running} {bs : Bytes} {hb : bs.length ≤ 32}
    (hdec : NextOp.At r.context.code r.pc (.push bs hb)) (hne : bs ≠ [])
    (hg : Gas.veryLow ≤ r.state.machine.gasLeft) (hr : r.state.machine.stack.length < 1024) :
    step r = .ok (.next (r.pc + bs.length + 1)
      (wordPost r.state (bs.toU256 :: r.state.machine.stack) Gas.veryLow)) := by
  have hc : SymbolicPush.cost bs = Gas.veryLow := by
    simp only [SymbolicPush.cost, hne, ↓reduceIte]
  rw [step_of_next hdec, SymbolicPush.step_success r bs hb (hc ▸ hg) hr (.inl hne)]
  simp only [SymbolicPush.post, wordPost, hc]

theorem step_binary {r : Frame.Running} {op : PlainOp} {f : U256 → U256 → U256} {c : Nat}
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

theorem step_unary {r : Frame.Running} {op : PlainOp} {f : U256 → U256} {c : Nat}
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
theorem step_context {r : Frame.Running} {op : PlainOp} {read : Word.View → U256} {c : Nat}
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

theorem step_dup {r : Frame.Running} {n : Fin 16} {v : U256}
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

theorem step_jumpdest {r : Frame.Running}
    (hdec : r.context.code.getOp r.pc = some (.jump .jumpdest))
    (hg : Gas.jumpdest ≤ r.state.machine.gasLeft) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state r.state.machine.stack Gas.jumpdest)) := by
  unfold step
  rw [show r.getOp = some (.jump .jumpdest) from hdec]
  simp only [JumpOp.step, JumpOp.stepCore, bind, Except.bind, Frame.State.withMachine, Frame.State.chargeGas,
    Frame.State.liftMachine, Machine.chargeGas, safeSub, hg, ↓reduceIte, Step.ofJump]
  rfl

/-- A `JUMPI` whose condition is not zero, to a jump destination. -/
theorem step_jumpi_taken {r : Frame.Running}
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
theorem step_jumpi_fall {r : Frame.Running}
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

theorem step_jump {r : Frame.Running}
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


theorem step_push0 {r : Frame.Running} {hb : ([] : Bytes).length ≤ 32}
    (hdec : NextOp.At r.context.code r.pc (.push [] hb))
    (hon : r.context.block.rules.opcodes.push0 = true)
    (hg : Gas.base ≤ r.state.machine.gasLeft) (hr : r.state.machine.stack.length < 1024) :
    step r = .ok (.next (r.pc + 1) (wordPost r.state (0 :: r.state.machine.stack) Gas.base)) := by
  rw [step_of_next hdec, SymbolicPush.step_success r [] hb hg hr (.inr hon)]
  rfl

/-- `SHR` (available from Constantinople): the second word shifted right by the first. -/
theorem step_shr {r : Frame.Running}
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

/-- `CALLDATALOAD`: the 32 bytes of call data at the offset, zero-filled. -/
theorem step_calldataload {r : Frame.Running}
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
theorem step_mstore {r : Frame.Running}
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

/-! ### The covered forks share one schedule -/

/-- The five covered forks charge by Prague's schedule and have no state gas. -/
theorem forks_gas : ∀ f ∈ Blanc.Chain.forks,
    (Fork.ruleSet f).gas = pragueGasSchedule ∧ (Fork.ruleSet f).stateGas = none := by
  decide

/-- The five covered forks have `PUSH0` and the shifts. -/
theorem forks_opcodes : ∀ f ∈ Blanc.Chain.forks,
    (Fork.ruleSet f).opcodes.push0 = true ∧ (Fork.ruleSet f).opcodes.shifts = true := by
  decide

end Blanc.Lift
