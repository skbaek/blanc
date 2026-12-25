import Blanc.Lift.GasWalkReply
import Blanc.Lift.GasWalkPriced
import Blanc.Lift.GasDelegate
import Blanc.Lift.CallBoundary

/-!
# One walk for "it finishes" and for "if it finishes" (contract-neutral)

A forward walk (`Blanc/Lift/GasWalk.lean`) asks at every step for the gas of that step, so it says
what a frame does when it has enough. What a frame returned *if* it finished needs no such figure:
a step that cannot pay halts the frame, and a halted frame did not finish. Here the two are one
walk.

* `Fails r`: the run from `r` does not finish (it halts, reverts or is a fault).
* `Lose P T G`: with less gas than `T`, a failed run is an allowed end of the walk.
* `Sh.pay`: a step whose price the walk may or may not be able to pay. If it cannot, the frame has
  less than `T` and the step halts it (`dead_*`), an allowed end; if it can, the walk goes on.
* `Sh.sloadPay`, `Sh.delegatePay`: the two steps whose price depends on what is warm.
* `failsAt`: a decidable check of the code alone, that from a program counter it runs straight to a
  `REVERT`; `fails_of_failsAt` says that a frame there fails in every state.
-/

namespace Blanc.Lift

open Jaune

/-- The run from `r` does not finish. -/
def Fails (r : Frame.Running) : Prop := ∀ d s, Frame.run r ≠ .ok (.finished d s)

theorem Fails.of_reach {r : Frame.Running} (h : Reach r Fails) : Fails r := by
  obtain ⟨s, ⟨p⟩, hs⟩ := h
  intro d t e
  exact hs d t ((Frame.Run.run_eq_of_prefix p.1).symm.trans e)

theorem Fails.of_next {r : Frame.Running} {pc : Nat} {s : Frame.State}
    (h : step r = .ok (.next pc s)) (f : Fails ⟨pc, r.context, s⟩) : Fails r :=
  .of_reach (.next h (.here f))

theorem Fails.of_halted {r : Frame.Running} {e : ExceptionalHalt} {s : Frame.State}
    (h : step r = .ok (.exit (.halted e s))) : Fails r := fun d t e' => by
  have := ((Frame.run_iff _ _).mp ⟨.halt (out := .ok (.halted e s)) h⟩).symm.trans e'
  cases this

theorem Fails.of_reverted {r : Frame.Running} {o : Bytes} {s : Frame.State}
    (h : step r = .ok (.exit (.reverted o s))) : Fails r := fun d t e' => by
  have := ((Frame.run_iff _ _).mp ⟨.halt (out := .ok (.reverted o s)) h⟩).symm.trans e'
  cases this

/-! ### Code that runs straight to a revert -/

/-- From `pc` the code decoded by `dec` runs through pushes, plain instructions and jump
destinations to a `REVERT`, within `n` instructions. -/
def failsAt (dec : Nat → Option Op) : Nat → Nat → Bool
  | 0, _ => false
  | n + 1, pc =>
    match dec pc with
    | some (.halt .revert) => true
    | some (.jump .jumpdest) => failsAt dec n (pc + 1)
    | some (.next (.plain op)) => failsAt dec n (pc + (NextOp.plain op).size)
    | some (.next (.push bs hb)) => failsAt dec n (pc + (NextOp.push bs hb).size)
    | _ => false

theorem fails_of_ofHalt {r : Frame.Running} {pc : Nat}
    {x : Except (ExceptionalHalt × Frame.State) Frame.State}
    (h : step r = .ok (Step.ofHalt pc x)) (f : ∀ s, Fails ⟨pc, r.context, s⟩) : Fails r := by
  cases x with
  | error e => exact Fails.of_halted h
  | ok s => exact Fails.of_next h (f s)

/-- As `fails_of_ofHalt`, with the state the step makes. -/
theorem fails_of_ofHalt' {r : Frame.Running} {pc : Nat}
    {x : Except (ExceptionalHalt × Frame.State) Frame.State}
    (h : step r = .ok (Step.ofHalt pc x)) (f : ∀ s, x = .ok s → False) : Fails r := by
  cases x with
  | error e => exact Fails.of_halted h
  | ok s => exact (f s rfl).elim

/-- As `fails_of_ofHalt`, going on at the state the step makes. -/
theorem fails_of_ofHalt'' {r : Frame.Running} {pc : Nat}
    {x : Except (ExceptionalHalt × Frame.State) Frame.State}
    (h : step r = .ok (Step.ofHalt pc x)) (f : ∀ s, x = .ok s → Fails ⟨pc, r.context, s⟩) :
    Fails r := by
  cases x with
  | error e => exact Fails.of_halted h
  | ok s => exact Fails.of_next h (f s rfl)

/-- **A frame at the head of straight code that ends in a `REVERT` fails, whatever its state.** -/
theorem fails_of_failsAt {code : ByteArray} {dec : Nat → Option Op}
    (hd : ∀ pc, dec pc = code.getOp pc) {ctx : CallContext} (hc : ctx.code = code) :
    ∀ (n pc : Nat), failsAt dec n pc = true → ∀ s, Fails ⟨pc, ctx, s⟩
  | 0, _, h, _ => by cases h
  | n + 1, pc, h, s => by
    unfold failsAt at h
    rw [hd, ← hc] at h
    split at h
    · rename_i e
      have st := step_of_halt (r := ⟨pc, ctx, s⟩) (l := .revert) e
      cases hx : HaltOp.step ctx s .revert with
      | error f =>
        intro d t e'
        rw [hx] at st
        have := ((Frame.run_iff _ _).mp ⟨.halt (out := .error f) st⟩).symm.trans e'
        cases this
      | ok x =>
        rw [hx] at st
        cases x with
        | finished d t =>
          exfalso
          revert hx
          simp only [HaltOp.step, Frame.Exit.catchHalt]
          split <;> intro hx <;> cases hx
          rename_i hy
          revert hy
          simp only [bind, Except.bind, pure, Except.pure]
          repeat' split
          all_goals intro hy; cases hy
        | reverted d t => exact Fails.of_reverted st
        | halted d t => exact Fails.of_halted st
    · rename_i e
      have st : step ⟨pc, ctx, s⟩ = .ok (Step.ofJump (JumpOp.step ⟨pc, ctx, s⟩ .jumpdest)) := by
        unfold step
        rw [show Frame.Running.getOp ⟨pc, ctx, s⟩ = some (.jump .jumpdest) from e]
      cases hx : JumpOp.stepCore pc ctx s .jumpdest with
      | error f =>
        rw [JumpOp.step, hx] at st
        exact Fails.of_halted st
      | ok x =>
        rw [JumpOp.step, hx] at st
        have hp : x.1 = pc + 1 := by
          simp only [JumpOp.stepCore, bind, Except.bind] at hx
          split at hx
          · cases hx
          · cases hx; rfl
        have f := fails_of_failsAt hd hc n _ h x.2
        rw [← hp] at f
        exact Fails.of_next st f
    · rename_i op e
      exact fails_of_ofHalt (step_of_next (r := ⟨pc, ctx, s⟩) e)
        (fails_of_failsAt hd hc n _ h)
    · rename_i bs hb e
      exact fails_of_ofHalt (step_of_next (r := ⟨pc, ctx, s⟩) e)
        (fails_of_failsAt hd hc n _ h)
    · cases h

/-! ### Paying for a step, or losing -/

/-- With less than `T` gas at the start, a failed run is an allowed end. -/
def Lose (P : Frame.Running → Prop) (T G : Nat) : Prop := G < T → ∀ r, Fails r → P r

theorem Lose.mono {P : Frame.Running → Prop} {T G G' : Nat} (L : Lose P T G) (h : G ≤ G') :
    Lose P T G' := fun lt => L (Nat.lt_of_le_of_lt h lt)

variable {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- **A step of price `k`**: with too little gas the frame dies there, which `L` allows because the
start had less than `T`; otherwise the walk takes the step. -/
theorem Sh.pay {pc : Nat} {s : Frame.State} {S : List U256} {m : Memory} {G c k T : Nat}
    (h : Sh W s S m G c) (L : Lose P T G) (hT : c + k ≤ T)
    (dead : s.machine.gasLeft < k → Fails ⟨pc, ctx, s⟩)
    (go : c + k ≤ G → Reach ⟨pc, ctx, s⟩ P) : Reach ⟨pc, ctx, s⟩ P := by
  by_cases hg : c + k ≤ G
  · exact go hg
  · exact Reach.here (L (by omega) _ (dead (by have := h.le; rw [h.gas]; omega)))

/-! ### A step that cannot pay halts the frame -/

section Dead

variable {r : Frame.Running}

/-- A word instruction whose price is above the gas left, whatever operands the stack gives it. -/
theorem dead_word {op : PlainOp} {row : WordRow} (hf : PlainOp.family op = .word row)
    (hdec : NextOp.At r.context.code r.pc (.plain op))
    (hg : ∀ args rest, r.state.machine.stack = Words.toList row.arity args ++ rest →
      r.state.machine.gasLeft < row.cost args) : Fails r := by
  refine fails_of_ofHalt' (pc := r.pc + (NextOp.plain op).size) (step_of_next hdec) fun s e => ?_
  simp only [PlainOp.step, PlainOp.stepCore, hf, Family.step] at e
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok e
  obtain ⟨_, args, rest, hs, paid, _⟩ := WordRow.step_ok hm
  have := hg args rest hs
  omega

/-- A word instruction of one fixed price. -/
theorem dead_fixed {op : PlainOp} {row : WordRow} (hf : PlainOp.family op = .word row)
    (hdec : NextOp.At r.context.code r.pc (.plain op)) {c : Nat} (hc : ∀ args, row.cost args = c)
    (hg : r.state.machine.gasLeft < c) : Fails r :=
  dead_word hf hdec fun args _ _ => by rw [hc]; exact hg

theorem dead_shuffle {op : PlainOp} {row : ShuffleRow} (hf : PlainOp.family op = .shuffle row)
    (hdec : NextOp.At r.context.code r.pc (.plain op))
    (hg : r.state.machine.gasLeft < row.cost) : Fails r := by
  refine fails_of_ofHalt' (pc := r.pc + (NextOp.plain op).size) (step_of_next hdec) fun s e => ?_
  simp only [PlainOp.step, PlainOp.stepCore, hf, Family.step] at e
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok e
  have := (ShuffleRow.step_ok hm).2.1
  omega

theorem dead_memory {op : PlainOp} {row : MemoryRow} (hf : PlainOp.family op = .memory row)
    (hdec : NextOp.At r.context.code r.pc (.plain op))
    (hg : ∀ args rest, r.state.machine.stack = Words.toList row.arity args ++ rest →
      r.state.machine.gasLeft <
        row.base args + r.state.machine.memoryExpansionCost (row.effect.ranges args)) :
    Fails r := by
  refine fails_of_ofHalt' (pc := r.pc + (NextOp.plain op).size) (step_of_next hdec) fun s e => ?_
  simp only [PlainOp.step, PlainOp.stepCore, hf, Family.step] at e
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok e
  obtain ⟨_, args, rest, _, hs, paid, _⟩ := MemoryRow.step_ok hm
  have := hg args rest hs
  omega

theorem dead_push {bs : Bytes} {hb : bs.length ≤ 32} (hne : bs ≠ [])
    (hdec : NextOp.At r.context.code r.pc (.push bs hb))
    (hg : r.state.machine.gasLeft < 3) : Fails r :=
  Fails.of_halted ((step_of_next hdec).trans (congrArg _
    (SymbolicPush.step_outOfGas r bs hb
      (by simp only [SymbolicPush.cost, hne, ↓reduceIte]; exact hg)
      (.inl hne))))

/-- The price of a jump instruction. -/
def jumpPrice : JumpOp → Nat
  | .jumpdest => 1
  | .jump => 8
  | .jumpi => 10

theorem dead_jump {j : JumpOp} {k : Nat} (hdec : r.context.code.getOp r.pc = some (.jump j))
    (hk : k = jumpPrice j)
    (hg : r.state.machine.gasLeft < k) : Fails r := by
  have st : step r = .ok (Step.ofJump (JumpOp.step r j)) := by
    unfold step
    rw [show r.getOp = some (.jump j) from hdec]
  cases hx : JumpOp.stepCore r.pc r.context r.state j with
  | error f =>
    rw [JumpOp.step, hx] at st
    exact Fails.of_halted st
  | ok x =>
    exfalso
    subst hk
    obtain ⟨pc, ctx, ⟨⟨stk, mem, gl, sg, rd⟩, w, sub, tr⟩⟩ := r
    dsimp only at hg hx
    cases j
    · replace hg := Nat.not_le.mpr (show gl < 8 from hg)
      rcases stk with _ | ⟨a, t⟩ <;>
        simp only [hg, JumpOp.stepCore, bind, Except.bind, Frame.State.chargeGas,
          Frame.State.liftMachine,
        Machine.chargeGas, safeSub, Frame.State.pop, Frame.State.liftMachineValue, Machine.pop,
        Frame.State.withMachine, Gas.mid,
        ↓reduceIte] at hx <;> cases hx
    · replace hg := Nat.not_le.mpr (show gl < 10 from hg)
      rcases stk with _ | ⟨a, _ | ⟨b, t⟩⟩ <;>
        simp only [hg, JumpOp.stepCore, bind, Except.bind, Frame.State.chargeGas,
          Frame.State.liftMachine,
        Machine.chargeGas, safeSub, Frame.State.pop, Frame.State.liftMachineValue, Machine.pop,
        Frame.State.withMachine, Gas.high,
        ↓reduceIte] at hx <;> cases hx
    · replace hg := Nat.not_le.mpr (show gl < 1 from hg)
      simp only [hg, JumpOp.stepCore, bind, Except.bind, Frame.State.chargeGas,
        Frame.State.liftMachine,
        Machine.chargeGas, safeSub, Gas.jumpdest, ↓reduceIte] at hx
      cases hx

/-- `SLOAD` of a slot: it halts, or pushes the word at a price of at most `2100`. -/
theorem sload_or_dead (hdec : NextOp.At r.context.code r.pc (.plain .sload))
    (hacc : r.context.block.rules.access = .eip2929)
    {k : U256} {rest : List U256} (hs : r.state.machine.stack = k :: rest)
    (hr : rest.length < 1024) :
    ∃ acc, (100 ≤ acc ∧ acc ≤ 2100) ∧ (r.state.machine.gasLeft < acc → Fails r) ∧
      (acc ≤ r.state.machine.gasLeft → ∃ s', step r = .ok (.next (r.pc + 1) s') ∧
        s'.machine.stack = (Jaune.State.get r.state.world.state r.context.recipient).storage.get k
          :: rest ∧ s'.machine.memory = r.state.machine.memory ∧
        s'.machine.gasLeft = r.state.machine.gasLeft - acc ∧ s'.world = r.state.world) := by
  by_cases hk : ((r.context.recipient, k) : Address × U256) ∈ r.state.accessedStorageKeys
  · refine ⟨Gas.warmStorageReadCost, by decide, fun hg => ?_, fun hg => ?_⟩
    · refine Fails.of_halted (e := ?ea) (s := ?sa) ((step_of_next hdec).trans ?a)
      case a =>
        simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
          ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish,
          Frame.State.liftRead, Frame.State.readView, hacc, hk,
          Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, Nat.not_le.mpr hg,
          ↓reduceIte, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
        rfl
    · obtain ⟨s', a, b, c, d, e, _⟩ := Forward.step_sload_warm hdec hacc hs hk hg hr
      exact ⟨s', a, b, c, d, e⟩
  · refine ⟨Gas.coldSloadCost, by decide, fun hg => ?_, fun hg => ?_⟩
    · refine Fails.of_halted (e := ?eb) (s := ?sb) ((step_of_next hdec).trans ?b)
      case b =>
        simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
          ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish,
          Frame.State.liftRead, Frame.State.readView, hacc, hk,
          Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, Nat.not_le.mpr hg,
          ↓reduceIte, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
        rfl
    · rw [step_of_next hdec]
      refine ⟨?t, ?h1, ?h2⟩
      case h1 =>
        simp only [NextOp.step, PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step,
          ReadRow.step, ReadTarget.pop, ReadPrice.quote, ReadResult.finish, ReadTarget.readKey,
          Frame.State.liftRead, Frame.State.readView, NextOp.size, hacc, hk,
          Machine.pop, hs, Frame.State.withMachine, Machine.chargeGas, safeSub, hg, ↓reduceIte,
          Machine.push, hr, Step.ofHalt, Bool.not_true, Bool.false_eq_true]
        rfl
      case h2 => exact ⟨rfl, rfl, rfl, rfl⟩

/-- `MSTORE` with too little gas for its price and the memory it adds. -/
theorem dead_mstore (hdec : NextOp.At r.context.code r.pc (.plain .mstore)) {i y : U256}
    {S : List U256} {m : Memory} (hs : r.state.machine.stack = i :: y :: S)
    (hm : r.state.machine.memory = m) {k : Nat}
    (hk : Gas.veryLow + (calculateMemoryGasCost (memorySizeAfterAccesses m.size [(i.toNat, 32)]) -
      calculateMemoryGasCost m.size) = k) (hg : r.state.machine.gasLeft < k) : Fails r := by
    refine dead_memory (op := .mstore) rfl hdec fun args rest e => ?_
    obtain ⟨a, b⟩ := args
    cases hs.symm.trans e
    rw [← hk, ← hm] at hg
    exact hg

/-- `KECCAK256` with too little gas for its price and the memory it adds. -/
theorem dead_keccak (hdec : NextOp.At r.context.code r.pc (.plain .keccak256)) {i n : U256}
    {S : List U256} (hs : r.state.machine.stack = i :: n :: S) {k : Nat}
    (hk : 30 + 6 * ceilDiv n.toNat 32 = k) (hg : r.state.machine.gasLeft < k) : Fails r := by
    refine dead_memory (op := .keccak256) rfl hdec fun args rest e => ?_
    obtain ⟨a, b⟩ := args
    cases hs.symm.trans e
    exact Nat.lt_of_lt_of_le hg (hk ▸ Nat.le_add_right _ _)

/-- `CALLDATACOPY` with too little gas for its price and the memory it adds. -/
theorem dead_calldatacopy (hdec : NextOp.At r.context.code r.pc (.plain .calldatacopy))
    {d o n : U256} {S : List U256} {m : Memory} (hs : r.state.machine.stack = d :: o :: n :: S)
    (hm : r.state.machine.memory = m) {k : Nat}
    (hk : Gas.veryLow + Gas.copy * ceilDiv n.toNat 32 + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(d.toNat, n.toNat)]) - calculateMemoryGasCost m.size) = k)
    (hg : r.state.machine.gasLeft < k) : Fails r := by
    refine dead_memory (op := .calldatacopy) rfl hdec fun args rest e => ?_
    obtain ⟨a, b, c⟩ := args
    cases hs.symm.trans e
    rw [← hk, ← hm] at hg
    exact hg

/-- `RETURNDATACOPY` with too little gas for its price and the memory it adds. -/
theorem dead_returndatacopy (hdec : NextOp.At r.context.code r.pc (.plain .returndatacopy))
    {d o n : U256} {S : List U256} {m : Memory} (hs : r.state.machine.stack = d :: o :: n :: S)
    (hm : r.state.machine.memory = m) {k : Nat}
    (hk : Gas.veryLow + Gas.returnDataCopy * ceilDiv n.toNat 32 + (calculateMemoryGasCost
      (memorySizeAfterAccesses m.size [(d.toNat, n.toNat)]) - calculateMemoryGasCost m.size) = k)
    (hg : r.state.machine.gasLeft < k) : Fails r := by
    refine dead_memory (op := .returndatacopy) rfl hdec fun args rest e => ?_
    obtain ⟨a, b, c⟩ := args
    cases hs.symm.trans e
    rw [← hk, ← hm] at hg
    exact hg

/-- `MLOAD` with less than its base price. -/
theorem dead_mload (hdec : NextOp.At r.context.code r.pc (.plain .mload))
    (hg : r.state.machine.gasLeft < 3) : Fails r :=
  dead_memory rfl hdec fun _ _ _ => Nat.lt_of_lt_of_le hg (Nat.le_add_right _ _)

/-- A `DELEGATECALL` that cannot pay the access to the code address halts. -/
theorem dead_delegatecall (hdec : NextOp.At r.context.code r.pc (.message .delegatecall))
    (hsg : r.context.block.rules.stateGas = none)
    (hacc : r.context.block.rules.access = .eip2929)
    {gas callee inI inS outI outS : U256} {rest : List U256}
    (hs : r.state.machine.stack = gas :: callee :: inI :: inS :: outI :: outS :: rest)
    (hnd : getDelegatedCodeAddress (r.state.code callee.toAddress) = none)
    (hg : r.state.machine.gasLeft <
      r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses) :
    Fails r := by
  obtain ⟨pc, ctx, ⟨⟨stk, mem, gl, sg, rd⟩, w, sub, tr⟩⟩ := r
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.accessedAddresses] at hdec hsg hacc hs hnd hg ⊢
  subst hs
  have hd : ∀ m : Machine, ForkRules.accessDelegation ctx.block.rules
      (Frame.State.addAccessedAddress ⟨m, w, sub, tr⟩ callee.toAddress) callee.toAddress =
        ⟨false, callee.toAddress, Frame.State.code ⟨m, w, sub, tr⟩ callee.toAddress, 0,
          Frame.State.addAccessedAddress ⟨m, w, sub, tr⟩ callee.toAddress⟩ :=
    fun m => accessDelegation_of_none _ _ _ hnd
  have hcost : ∀ ext, ¬ (MessageCall.gasCostAndChildGas 0 gas.toNat gl ext
      (ctx.block.rules.gas.accessCost callee.toAddress sub.accessedAddresses)).1 + ext ≤ gl := by
    intro ext
    simp only [MessageCall.gasCostAndChildGas,
      show gl <
        ctx.block.rules.gas.accessCost callee.toAddress sub.accessedAddresses + ext by omega,
      ↓reduceIte]
    omega
  refine Fails.of_halted (e := ?e) (s := ?s) ((step_of_next hdec).trans ?h)
  case h =>
    simp only [NextOp.step, MessageOp.step, hsg, hacc, MessageOp.Outcome.ofExcept,
      MessageOp.Outcome.toStep, NextOp.size, Frame.State.pop, Frame.State.popToAddress,
      Frame.State.popToNat, Frame.State.liftMachineValue, Machine.pop, Machine.popToAddress,
      Machine.popToNat, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, hd]
    simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
      Frame.State.addAccessedAddress, Frame.State.withSubstate, Machine.memoryExpansionCost,
      Nat.add_zero, Frame.State.chargeGas, Step.ofHalt,
      Frame.State.liftMachine, Machine.chargeGas, safeSub, hcost, ↓reduceIte]
    rfl

/-- At the last call depth a `DELEGATECALL` makes no call and pushes zero: the frame fails if it
fails wherever it goes on with a zero on the stack. -/
theorem fails_delegatecall_depth (hdec : NextOp.At r.context.code r.pc (.message .delegatecall))
    (hsg : r.context.block.rules.stateGas = none)
    (hacc : r.context.block.rules.access = .eip2929)
    {gas callee inI inS outI outS : U256} {rest : List U256}
    (hs : r.state.machine.stack = gas :: callee :: inI :: inS :: outI :: outS :: rest)
    (hnd : getDelegatedCodeAddress (r.state.code callee.toAddress) = none)
    (hdepth : r.context.depthLeft = 0)
    (next : ∀ s, s.machine.stack = 0 :: rest → Fails ⟨r.pc + 1, r.context, s⟩) : Fails r := by
  obtain ⟨pc, ctx, ⟨⟨stk, mem, gl, sg, rd⟩, w, sub, tr⟩⟩ := r
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.accessedAddresses] at hdec hsg hacc hs hnd hdepth next ⊢
  subst hs
  have hd : ∀ m : Machine, ForkRules.accessDelegation ctx.block.rules
      (Frame.State.addAccessedAddress ⟨m, w, sub, tr⟩ callee.toAddress) callee.toAddress =
        ⟨false, callee.toAddress, Frame.State.code ⟨m, w, sub, tr⟩ callee.toAddress, 0,
          Frame.State.addAccessedAddress ⟨m, w, sub, tr⟩ callee.toAddress⟩ :=
    fun m => accessDelegation_of_none _ _ _ hnd
  have key : ∃ x, MessageOp.step ctx ⟨⟨gas :: callee :: inI :: inS :: outI :: outS :: rest, mem, gl,
      sg, rd⟩, w, sub, tr⟩ .delegatecall = .done x ∧
        ∀ s, x = .ok s → s.machine.stack = 0 :: rest := by
    simp only [MessageOp.step, hsg, hacc, Frame.State.pop, Frame.State.popToAddress,
      Frame.State.popToNat, Frame.State.liftMachineValue, Machine.pop, Machine.popToAddress,
      Machine.popToNat, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, hd,
      prepareCall.step, hdepth, ↓reduceIte]
    generalize hc : Frame.State.chargeGas _ _ = e
    cases e with
    | error e => exact ⟨_, rfl, fun s h => by cases h⟩
    | ok v =>
      obtain ⟨m, hm, rfl⟩ := liftMachine_ok hc
      obtain ⟨_, rfl⟩ := InstructionStep.chargeGas_eq_ok hm
      dsimp only
      generalize hp : Frame.State.push _ _ = e
      cases e with
      | error e => exact ⟨_, rfl, fun s h => by cases h⟩
      | ok t =>
        refine ⟨_, rfl, fun s h => ?_⟩
        cases h
        obtain ⟨m, hm, rfl⟩ := liftMachine_ok hp
        unfold Machine.push at hm
        split at hm
        · cases hm; rfl
        · cases hm
  obtain ⟨x, e, stack⟩ := key
  refine fails_of_ofHalt'' (pc := pc + 1) (x := x) ((step_of_next hdec).trans ?_)
    fun s hs => next s (stack s hs)
  simp only [NextOp.step, e]
  rfl

end Dead

/-- **`SLOAD`, whatever is warm and whatever gas is left.** As `Sh.sload`, but the frame need not
have the cold price: if it cannot pay the price it is asked, it had less than `T`. -/
theorem Sh.sloadPay {pc : Nat} {s : Frame.State} {key : U256} {S : List U256} {m : Memory}
    {G c T : Nat} (h : Sh W s (key :: S) m G c) (L : Lose P T G) (hT : c + 2100 ≤ T)
    (hdec : NextOp.At ctx.code pc (.plain .sload))
    (hf : WalkRules ctx.block.fork) (hr : S.length < 1024) (c' : Nat) (hc' : c + 2100 = c')
    (k : ∀ s' G', G ≤ G' → G' ≤ G + 2000 → Lose P T G' →
      Sh W s' ((Jaune.State.get W.state ctx.recipient).storage.get key :: S) m G' c' →
        Reach ⟨pc + 1, ctx, s'⟩ P) :
    Reach ⟨pc, ctx, s⟩ P := by
  have hle := h.le
  obtain ⟨acc, hacc, dead, next⟩ :=
    sload_or_dead (r := ⟨pc, ctx, s⟩) hdec (forks_access _ hf).2 h.stack hr
  dsimp only at dead next
  by_cases hg : acc ≤ s.machine.gasLeft
  · obtain ⟨s', hstep, hstk, hmem, hgas, hw⟩ := next hg
    rw [h.gas] at hg hgas
    refine Reach.next hstep (k s' (G + (2100 - acc)) (by omega) (by omega) (L.mono (by omega))
      ⟨by rw [hstk, h.world], by rw [hmem, h.memory], by omega, by omega, by rw [hw, h.world]⟩)
  · exact Reach.here (L (by rw [h.gas] at hg; omega) _ (dead (by omega)))

/-! ### Through a `DELEGATECALL`, both ways -/

/-- The context a `DELEGATECALL` gives its child: the caller's own, one level deeper, with the code
address's code and the input window as call data. -/
def delegated (ctx : CallContext) (code : ByteArray) (data : Bytes) : CallContext :=
  { ctx with depthLeft := ctx.depthLeft - 1, code := code, calldata := data }

/-- A frame that ends with one exit cannot end with another. -/
theorem run_of {r : Frame.Running} {x : Except Fault Frame.Exit} (h : Frame.run r = x) :
    Nonempty (Frame.Run r (.exit x)) := (Frame.run_iff _ _).mpr h

/-- A call child settles as a success only from a finished exit, with its output and world. -/
theorem settled_success {f : Frame} {e : Frame.Exit} {out : Bytes} {gl : Nat} {sg : StateGasMeter}
    {w : World} {sub : Substate} {tr : Trail} (hk : f.message.kind = .call)
    (h : settle f e = .ok (.success out gl sg w sub tr)) :
    ∃ o, e = .finished out o ∧ o.world = w := by
  cases e with
  | finished output o =>
    rw [MessageExecution.settle_ok_call f output o hk] at h
    cases h
    exact ⟨o, rfl, rfl⟩
  | reverted => cases h
  | halted => cases h

/-- **What a frame that finished past a `DELEGATECALL` tells of its child.** The call has no output
window, and the frame cannot finish from a zero status. If the frame finishes, then the call was
made at a depth that allows it; the child ran from a fresh state on the same world and finished;
and the frame went on with status one and the child's output as its return data. -/
theorem Sh.delegate_finished {pc : Nat} {s : Frame.State} {gas callee inI inS outI : U256}
    {S : List U256} {m : Memory} {G c : Nat} {d : Bytes} {last : Frame.State}
    (h : Sh W s (gas :: callee :: inI :: inS :: outI :: 0 :: S) m G c)
    (hdec : NextOp.At ctx.code pc (.message .delegatecall))
    (hf : WalkRules ctx.block.fork) (room : S.length < 1024)
    (hnd : getDelegatedCodeAddress (W.state.get callee.toAddress).code = none)
    (hp : ¬ ctx.block.rules.isPrecompile callee.toAddress)
    (hext : memorySizeAfterAccesses m.size
      [(inI.toNat, inS.toNat), (outI.toNat, (0 : U256).toNat)] = m.size)
    (failed : ∀ t, t.machine.stack = 0 :: S → Fails ⟨pc + 1, ctx, t⟩)
    (done : Frame.run ⟨pc, ctx, s⟩ = .ok (.finished d last)) :
    ctx.depthLeft ≠ 0 ∧ ∃ t g out o resumed G',
      Sh W t [] Memory.empty g 0 ∧
      Frame.run ⟨0, delegated ctx (W.state.get callee.toAddress).code
        (Array.sliceD m.data inI.toNat inS.toNat 0), t⟩ = .ok (.finished out o) ∧
      Sh o.world resumed (1 :: S) m G' 0 ∧ resumed.machine.returnData = out ∧
      Frame.run ⟨pc + 1, ctx, resumed⟩ = .ok (.finished d last) := by
  have hsg := (forks_gas _ hf).2
  have hacc := (forks_access _ hf).2
  have hnd' : getDelegatedCodeAddress (s.code callee.toAddress) = none := by
    show getDelegatedCodeAddress (Jaune.State.get s.world.state _).code = none
    rw [h.world]; exact hnd
  have depth : ctx.depthLeft ≠ 0 := fun hz =>
    fails_delegatecall_depth (r := ⟨pc, ctx, s⟩) hdec hsg hacc h.stack hnd' hz failed _ _ done
  refine ⟨depth, ?_⟩
  by_cases pay : ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses ≤
      s.machine.gasLeft
  swap
  · exact absurd done (dead_delegatecall (r := ⟨pc, ctx, s⟩) hdec hsg hacc h.stack hnd'
      (Nat.not_le.mp pay) _ _)
  have spawn := Forward.step_delegatecall (r := ⟨pc, ctx, s⟩) hdec hsg hacc h.stack hnd' depth
    (ext := 0) (by dsimp only; rw [h.memory, hext, Nat.sub_self]) pay (cost := _) (grant := _) rfl
  dsimp only [Nat.add_zero] at spawn
  rw [h.memory, show s.code callee.toAddress = (W.state.get callee.toAddress).code by
    rw [← h.world]] at spawn
  generalize hchild : (Frame.mk _ _ : Frame) = child at spawn
  obtain ⟨⟨pc', c', t⟩, entered, zero, context, initial⟩ :=
    enter_delegate_fresh (f := child) (a := callee.toAddress) (by rw [← hchild]; rfl)
      (by rw [← hchild]; rfl) (by rw [← hchild]; rfl) (by rw [← hchild]; exact hp)
  change pc' = 0 at zero
  change c' = child.message.context at context
  subst pc' c'
  have start : Sh W t [] Memory.empty child.message.gas 0 := by
    have : child.checkpoint.world = W := by rw [← hchild]; exact h.world
    exact this ▸ initial
  have mem : child.checkpoint.memory = m := by
    rw [← hchild]
    change s.machine.memory.extends _ = m
    rw [h.memory]
    exact extends_of_inside hext
  have stack : child.checkpoint.stack = S := by rw [← hchild]; rfl
  have kind : child.message.kind = .call := by rw [← hchild]; rfl
  have ctxEq : child.message.context = delegated ctx (W.state.get callee.toAddress).code
      (Array.sliceD m.data inI.toNat inS.toNat 0) := by rw [← hchild]; rfl
  rw [ctxEq] at entered
  obtain ⟨run⟩ := run_of done
  cases run with
  | halt e => rw [spawn] at e; cases e
  | next e _ => rw [spawn] at e; cases e
  | callDone e en _ _ =>
    cases spawn.symm.trans e
    cases entered.symm.trans en
  | callDoneEnd e en _ =>
    cases spawn.symm.trans e
    cases entered.symm.trans en
  | callRanEnd e en _ re =>
    cases spawn.symm.trans e
    exfalso
    revert re
    unfold resumeCaller
    split
    · intro re; cases re
    · split <;> intro re <;> cases re
  | @callRan _ _ _ _ _ raw _ _ e en cr re tl =>
    cases spawn.symm.trans e
    cases entered.symm.trans en
    have tail := (Frame.run_iff _ _).mp ⟨tl⟩
    obtain ⟨v, hv, hr⟩ := Blanc.Lift.resumeCaller_ok re
    rcases resume_call_result hsg rfl hr with ⟨_, st, _⟩ | ⟨out, gl, sg, w', sub, tr, rfl, _⟩
    · exact (failed _ (by rw [← stack]; exact st) _ _ tail).elim
    · cases raw with
      | error f => cases hv
      | ok x =>
        obtain ⟨o, rfl, world⟩ := settled_success kind hv
        obtain ⟨resumed', same, shape, reply⟩ :=
          resumeCallSuccessNoCopy (ctx := ctx) (child := child)
          (W := w') (offset := outI.toNat) (returnedGas := gl) (output := out) (meter := sg)
          (sub := sub) (trail := tr) hf stack room
        change resumeCaller _ child ⟨.call outI.toNat 0, false⟩ (settle child (.finished out o)) = _
          at re
        rw [show settle child (.finished out o) = _ from hv, same] at re
        cases re
        rw [mem, ← world] at shape
        exact ⟨t, _, out, o, _, _, start, (Frame.run_iff _ _).mp ⟨cr⟩, shape, reply, tail⟩

/-- **A frame past a `DELEGATECALL` finishes when its child does.** At the `GAS` word of a frame
with `2600` for the access, the child starts fresh on the same world with at least the 63/64 of
what is left after a cold access. If it finishes from any such state with the output `out` and
spends at most `budget`, and the frame finishes with `out` from status one with the gas it then has
(at least the 1/64 it kept, and all but `2600 + budget` of what it had), the frame finishes with
`out`. `Q` is what is known of its last state. -/
theorem Sh.delegate_finishes {pc : Nat} {s : Frame.State} {callee inI inS outI : U256}
    {S : List U256} {m : Memory} {G c budget : Nat} {out : Bytes} {code : ByteArray}
    {Q : Frame.State → Prop}
    (h : Sh W s ((G - c).toU256 :: callee :: inI :: inS :: outI :: 0 :: S) m G c)
    (hc : ctx.code = code) (hdec : nextAt code pc (.message .delegatecall) = true)
    (hf : WalkRules ctx.block.fork) (room : S.length < 1024) (depth : ctx.depthLeft ≠ 0)
    (hnd : getDelegatedCodeAddress (W.state.get callee.toAddress).code = none)
    (hp : ¬ ctx.block.rules.isPrecompile callee.toAddress)
    (hext : memorySizeAfterAccesses m.size
      [(inI.toNat, inS.toNat), (outI.toNat, (0 : U256).toNat)] = m.size)
    (hg : c + 2600 ≤ G) (hG : G < 2 ^ 256)
    (body : ∀ t g, except64th (G - c - 2600) ≤ g → Sh W t [] Memory.empty g 0 →
      ∃ o, Frame.run ⟨0, delegated ctx (W.state.get callee.toAddress).code
        (Array.sliceD m.data inI.toNat inS.toNat 0), t⟩ = .ok (.finished out o) ∧
          g ≤ o.machine.gasLeft + budget)
    (tail : ∀ (w : World) t g, (G - c - 2600) / 64 ≤ g → G - c ≤ g + 2600 + budget →
      Sh w t (1 :: S) m g 0 → t.machine.returnData = out →
        ∃ o, Frame.run ⟨pc + 1, ctx, t⟩ = .ok (.finished out o) ∧ Q o) :
    ∃ o, Frame.run ⟨pc, ctx, s⟩ = .ok (.finished out o) ∧ Q o := by
  obtain ⟨acc, hacc, spawn⟩ := h.delegatecall_step hc hdec hf hnd depth
    (by rw [hext, Nat.sub_self]) hg hG
  generalize hchild : (Frame.mk _ _ : Frame) = child at spawn
  obtain ⟨⟨pc', c', t⟩, entered, zero, context, initial⟩ :=
    enter_delegate_fresh (f := child) (a := callee.toAddress) (by rw [← hchild]; rfl)
      (by rw [← hchild]; rfl) (by rw [← hchild]; rfl) (by rw [← hchild]; exact hp)
  change pc' = 0 at zero
  change c' = child.message.context at context
  subst pc' c'
  have start : Sh W t [] Memory.empty child.message.gas 0 := by
    have : child.checkpoint.world = W := by rw [← hchild]; exact h.world
    exact this ▸ initial
  have mem : child.checkpoint.memory = m := by
    rw [← hchild]
    change s.machine.memory.extends _ = m
    rw [h.memory]
    exact extends_of_inside hext
  have stack : child.checkpoint.stack = S := by rw [← hchild]; rfl
  have kind : child.message.kind = .call := by rw [← hchild]; rfl
  have grant : child.message.gas = except64th (G - c - acc) := by rw [← hchild]; rfl
  have kept : child.checkpoint.gasLeft = G - c - (except64th (G - c - acc) + acc) := by
    rw [← hchild]
    change s.machine.gasLeft - _ = _
    rw [h.gas]
  have ctxEq : child.message.context = delegated ctx (W.state.get callee.toAddress).code
      (Array.sliceD m.data inI.toNat inS.toNat 0) := by rw [← hchild]; rfl
  rw [ctxEq] at entered
  obtain ⟨o, ran, spent⟩ := body t _ (by rw [grant]; exact except64th_mono (by omega)) start
  obtain ⟨ran⟩ := run_of ran
  have settled := MessageExecution.settle_ok_call child out o kind
  obtain ⟨resumed, restart, shape, reply⟩ := resumeCallSuccessNoCopy (ctx := ctx) (child := child)
    (W := o.world) (offset := outI.toNat) (returnedGas := o.machine.gasLeft) (output := out)
    (meter := o.machine.stateGas)
    (sub := (o.recordTouch child.message.context.block.rules true
      child.message.context.recipient).substate)
    (trail := (o.recordTouch child.message.context.block.rules true
      child.message.context.recipient).trail) hf stack room
  rw [mem, kept] at shape
  rw [grant] at spent
  obtain ⟨last, done, q⟩ := tail _ resumed _ (by unfold except64th; omega)
    (by unfold except64th at spent ⊢; omega) shape reply
  obtain ⟨done⟩ := run_of done
  obtain ⟨whole⟩ := followSettledCall (r := ⟨pc, ctx, s⟩) spawn entered ran settled restart done
  exact ⟨last, (Frame.run_iff _ _).mp ⟨whole⟩, q⟩

/-! ### The same, at the walk's program counter and bytes -/

section Die

variable {code : ByteArray} {pc : Nat} {s : Frame.State}

theorem die_push (hc : ctx.code = code) {bs : Bytes} {hb : bs.length ≤ 32} (hne : bs ≠ [])
    (hdec : nextAt code pc (.push bs hb) = true) :
    s.machine.gasLeft < 3 → Fails ⟨pc, ctx, s⟩ :=
  dead_push (r := ⟨pc, ctx, s⟩) hne (dec_push hc hdec)

theorem die_word (hc : ctx.code = code) (op : PlainOp) {row : WordRow} {c : Nat}
    (hf : PlainOp.family op = .word row) (hcost : ∀ args, row.cost args = c)
    (hdec : nextAt code pc (.plain op) = true) :
    s.machine.gasLeft < c → Fails ⟨pc, ctx, s⟩ :=
  dead_fixed (r := ⟨pc, ctx, s⟩) hf (dec_plain hc hdec) hcost

theorem die_shuffle (hc : ctx.code = code) (op : PlainOp) {row : ShuffleRow} {c : Nat}
    (hf : PlainOp.family op = .shuffle row) (hcost : row.cost = c)
    (hdec : nextAt code pc (.plain op) = true) :
    s.machine.gasLeft < c → Fails ⟨pc, ctx, s⟩ :=
  fun hg => dead_shuffle (r := ⟨pc, ctx, s⟩) hf (dec_plain hc hdec) (hcost ▸ hg)

theorem die_jump (hc : ctx.code = code) (j : JumpOp) {c : Nat} (hcost : c = jumpPrice j)
    (hdec : jumpAt code pc j = true) : s.machine.gasLeft < c → Fails ⟨pc, ctx, s⟩ :=
  dead_jump (r := ⟨pc, ctx, s⟩) (dec_jump hc hdec) hcost

theorem die_mload (hc : ctx.code = code) (hdec : nextAt code pc (.plain .mload) = true) :
    s.machine.gasLeft < 3 → Fails ⟨pc, ctx, s⟩ :=
  dead_mload (r := ⟨pc, ctx, s⟩) (dec_plain hc hdec)

end Die

/-! ### The walk's steps as tactics

One tactic a decoded instruction, for a goal `Reach ⟨pc, ctx, _⟩ P`. Each names the program counter
and the gas spent after it, and each reads from the caller's context, by name: `h`, the shape
(`Sh`); `hc : ctx.code = code`; `L : Lose P T G` with a numeral `T`; `hf`, the fork's rules; and the
contract's `nextAt_trie` and `jumpAt_trie`, its bytes read through the certified trie. The new shape
is again `h`. -/

/-- A walk's stack, written out, is short of the limit. -/
scoped macro "walk_room" : tactic =>
  `(tactic| (simp only [List.length_cons, List.length_nil]; omega))

set_option hygiene false in
scoped macro "pay_push" pc:term:max bs:term:max v:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 3) (by decide) (die_push hc (bs := $bs) (hb := by decide)
    (by decide) (nextAt_trie (by decide +kernel))) fun hg => h.push hc $bs (by decide)
    (nextAt_trie (by decide +kernel)) (by decide) hg (by walk_room) $v $c (by decide +kernel) rfl
    fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_dup" pc:term:max n:term:max v:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 3) (by decide) (die_shuffle hc (.dup $n) rfl rfl (nextAt_trie
    (by decide +kernel))) fun hg => h.dup hc $n (v := $v) rfl (nextAt_trie (by decide +kernel))
    hg (by walk_room) $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_swap" pc:term:max n:term:max S:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 3) (by decide) (die_shuffle hc (.swap $n) rfl rfl (nextAt_trie
    (by decide +kernel))) fun hg => h.swap hc $n (S' := $S) rfl (nextAt_trie (by decide +kernel))
    hg $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_bin" pc:term:max op:term:max v:term:max pf:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 3) (by decide) (die_word hc ($op) rfl (fun _ => rfl)
    (nextAt_trie (by decide +kernel))) fun hg => h.bin hc (op := $op) rfl (nextAt_trie
    (by decide +kernel)) hg (by walk_room) $v $pf $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_un" pc:term:max op:term:max v:term:max pf:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 3) (by decide) (die_word hc ($op) rfl (fun _ => rfl)
    (nextAt_trie (by decide +kernel))) fun hg => h.un hc (op := $op) rfl (nextAt_trie
    (by decide +kernel)) hg (by walk_room) $v $pf $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_shl" pc:term:max v:term:max pf:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 3) (by decide) (die_word hc (.shl) rfl (fun _ => rfl)
    (nextAt_trie (by decide +kernel))) fun hg => h.shl hc (nextAt_trie (by decide +kernel))
    (forks_opcodes _ hf).2 hg (by walk_room) $v $pf $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_shr" pc:term:max v:term:max pf:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 3) (by decide) (die_word hc (.shr) rfl (fun _ => rfl)
    (nextAt_trie (by decide +kernel))) fun hg => h.shrv hc (nextAt_trie (by decide +kernel))
    (forks_opcodes _ hf).2 hg (by walk_room) $v $pf $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_pop" pc:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 2) (by decide) (die_word hc (.pop) rfl (fun _ => rfl)
    (nextAt_trie (by decide +kernel))) fun hg => h.pop hc (nextAt_trie (by decide +kernel)) hg $c
    rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_caller" pc:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 2) (by decide) (die_word hc (.caller) rfl (fun _ => rfl)
    (nextAt_trie (by decide +kernel))) fun hg => h.caller hc (nextAt_trie (by decide +kernel)) hg
    (by walk_room) $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_callvalue" pc:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 2) (by decide) (die_word hc (.callvalue) rfl (fun _ => rfl)
    (nextAt_trie (by decide +kernel))) fun hg => h.callvalue hc (nextAt_trie (by decide +kernel))
    hg (by walk_room) $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_gas" pc:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 2) (by decide) (die_word hc (.gas) rfl (fun _ => rfl)
    (nextAt_trie (by decide +kernel))) fun hg => h.gasop hc (nextAt_trie (by decide +kernel)) hg
    (by walk_room) $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_calldatasize" pc:term:max v:term:max pf:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 2) (by decide) (die_word hc (.calldatasize) rfl (fun _ => rfl)
    (nextAt_trie (by decide +kernel))) fun hg => h.calldatasize hc (nextAt_trie
    (by decide +kernel)) hg (by walk_room) $c rfl fun _ h => ?_;
  replace h := h.top_eq (b := $v) $pf))

set_option hygiene false in
scoped macro "pay_calldataload" pc:term:max v:term:max pf:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 3) (by decide) (die_word hc (.calldataload) rfl (fun _ => rfl)
    (nextAt_trie (by decide +kernel))) fun hg => h.calldataload hc (nextAt_trie
    (by decide +kernel)) hg (by walk_room) $c rfl fun _ h => ?_;
  replace h := h.top_eq (b := $v) $pf))

set_option hygiene false in
scoped macro "pay_dest" pc:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 1) (by decide) (die_jump hc .jumpdest rfl (jumpAt_trie
    (by decide +kernel))) fun hg => h.jumpdest hc (jumpAt_trie (by decide +kernel)) hg $c rfl fun
    _ h => ?_))

set_option hygiene false in
scoped macro "pay_jump" pc:term:max t:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 8) (by decide) (die_jump hc .jump rfl (jumpAt_trie
    (by decide +kernel))) fun hg => h.jump hc (jumpAt_trie (by decide +kernel))
    (by decide +kernel) hg $t $c (by decide) rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_taken" pc:term:max t:term:max pf:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 10) (by decide) (die_jump hc .jumpi rfl (jumpAt_trie
    (by decide +kernel))) fun hg => h.jumpi_taken hc (jumpAt_trie (by decide +kernel)) $pf
    (by decide +kernel) hg $t $c (by decide) rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_fall" pc:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 10) (by decide) (die_jump hc .jumpi rfl (jumpAt_trie
    (by decide +kernel))) fun hg => h.jumpi_fall hc (jumpAt_trie (by decide +kernel)) hg $c rfl
    fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_mload" pc:term:max size:term:max v:term:max pf:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := 3) (by decide) (die_mload hc (nextAt_trie
    (by decide +kernel))) fun hg => h.mload hc (nextAt_trie (by decide +kernel)) $size hg
    (by walk_room) $v $pf $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_mstore" pc:term:max k:term:max pf:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := $k) (by decide) (dead_mstore (r := ⟨$pc, ctx, _⟩) (dec_plain
    (pc := $pc) hc (nextAt_trie (by decide +kernel))) h.stack h.memory $pf) fun hg => h.mstore hc
    (nextAt_trie (by decide +kernel)) (k := $k) $pf hg $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_calldatacopy" pc:term:max k:term:max pf:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := $k) (by decide) (dead_calldatacopy (r := ⟨$pc, ctx, _⟩)
    (dec_plain (pc := $pc) hc (nextAt_trie (by decide +kernel))) h.stack h.memory $pf) fun hg =>
    h.calldatacopy hc (nextAt_trie (by decide +kernel)) (k := $k) $pf hg $c rfl fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_keccak" pc:term:max k:term:max size:term:max v:term:max pf:term:max c:term:max
    : tactic =>
  `(tactic| (
  refine h.pay (pc := $pc) L (k := $k) (by decide) (dead_keccak (r := ⟨$pc, ctx, _⟩) (dec_plain
    (pc := $pc) hc (nextAt_trie (by decide +kernel))) h.stack (by decide)) fun hg => h.keccak hc
    (nextAt_trie (by decide +kernel)) $size (k := $k) (by decide) hg (by walk_room) $v $pf $c rfl
    fun _ h => ?_))

set_option hygiene false in
scoped macro "pay_sload" pc:term:max c:term:max : tactic =>
  `(tactic| (
  refine h.sloadPay (pc := $pc) L (by decide) (dec_plain (pc := $pc) hc (nextAt_trie
    (by decide +kernel))) hf (by walk_room) $c rfl fun _ G' lo hi L h => ?_))

end Blanc.Lift
