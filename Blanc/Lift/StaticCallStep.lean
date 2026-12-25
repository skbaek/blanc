import Blanc.Lift.GasWalkPriced

/-! # A STATICCALL in a forward gas walk, any gas word, memory window or outcome

`Sh.staticcall_step` gives the whole child message and the caller's checkpoint
from the six operands: the child gets the smaller of the gas word and all but
one sixty-fourth of what the access and the memory leave. The three `resume`
theorems give the caller's next state after a success, a revert and a halt.
`CallDone` names a call that finished at entry, as a precompile's does. -/

namespace Blanc.Lift

open Jaune

variable {code : ByteArray} {ctx : CallContext} {P : Frame.Running → Prop} {W : World}

/-- Cancun through BPO2 have the rules the gas walks use. -/
theorem walkRules_of_cancun_to_bpo2 {f : Fork}
    (fork : f ∈ [Fork.cancun, .prague, .osaka, .bpo1, .bpo2]) : WalkRules f := by
  have rules : ∀ f ∈ [Fork.cancun, .prague, .osaka, .bpo1, .bpo2],
      (Fork.ruleSet f).gas = pragueGasSchedule ∧ (Fork.ruleSet f).stateGas = none ∧
      (Fork.ruleSet f).opcodes.push0 = true ∧ (Fork.ruleSet f).opcodes.shifts = true ∧
      (Fork.ruleSet f).opcodes.transient = true ∧ (Fork.ruleSet f).opcodes.mcopy = true ∧
      (Fork.ruleSet f).access = .eip2929 ∧ (Fork.ruleSet f).sstore = istanbulSstore ∧
      ∀ a ∈ (Fork.ruleSet f).precompiles, a.toNat ≤ 0x100 := by
    decide +kernel
  obtain ⟨gas, noStateGas, push0, shifts, transient, mcopy, access, sstore, low⟩ := rules f fork
  exact ⟨gas, noStateGas, push0, shifts, transient, mcopy, access, sstore, low⟩

/-- The gas a zero-value call hands its child: the smaller of the gas word and
all but one sixty-fourth of what remains. -/
def childGrant (gas : U256) (left : Nat) : Nat := min gas.toNat (except64th left)

theorem childGrant_le (gas : U256) (left : Nat) : childGrant gas left ≤ left :=
  Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)

theorem childGrant_mono (gas : U256) {a b : Nat} (h : a ≤ b) : childGrant gas a ≤ childGrant gas b :=
  Nat.le_min.mpr ⟨Nat.min_le_left _ _,
    Nat.le_trans (Nat.min_le_right _ _) (except64th_mono h)⟩

/-- **The `STATICCALL` step of a walk.** The child is called as `callee` by the
frame's own account, with no value, static, one level deeper, on the bytes of
the input window. The access price `acc` is 100 for a warm callee and 2600 for a
cold one (`staticcall_access`); `ext` pays for the memory the two windows add. -/
theorem Sh.staticcall_step {pc : Nat} {s : Frame.State} {gas callee inI inS outI outS : U256}
    {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s (gas :: callee :: inI :: inS :: outI :: outS :: S) m G c)
    (hdec : NextOp.At ctx.code pc (.message .staticcall))
    (hf : WalkRules ctx.block.fork)
    (hnd : getDelegatedCodeAddress (W.state.get callee.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0)
    {ext : Nat} (hext : calculateMemoryGasCost (memorySizeAfterAccesses m.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) - calculateMemoryGasCost m.size = ext)
    {acc : Nat} (hacc : pragueGasSchedule.accessCost callee.toAddress s.accessedAddresses = acc)
    (hg : c + acc + ext ≤ G) :
    step ⟨pc, ctx, s⟩ = .ok (.spawn
      ⟨callMessage ctx (childGrant gas (G - (c + acc + ext))) 0 ctx.recipient callee.toAddress
          callee.toAddress true true (Array.sliceD m.data inI.toNat inS.toNat 0)
          (W.state.get callee.toAddress).code false,
        callCheckpoint s callee.toAddress S (childGrant gas (G - (c + acc + ext)) + acc + ext)
          [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]⟩
      ⟨.call outI.toNat outS.toNat, false⟩ (pc + 1)) := by
  have price : ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses = acc := by
    rw [show ctx.block.rules.gas = pragueGasSchedule from (forks_gas _ hf).1]
    exact hacc
  have hq : MessageCall.gasCostAndChildGas 0 gas.toNat s.machine.gasLeft ext
      (ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses) =
        (childGrant gas (G - (c + acc + ext)) + acc, childGrant gas (G - (c + acc + ext))) := by
    rw [price, h.gas]
    simp only [MessageCall.gasCostAndChildGas, ↓reduceIte, childGrant, Nat.add_zero]
    rw [ite_eq_right (by omega), show G - c - ext - acc = G - (c + acc + ext) by omega]
  have hs := Forward.step_staticcall (r := ⟨pc, ctx, s⟩) hdec
    (forks_gas _ hf).2 (forks_access _ hf).2 h.stack
    (by
      show getDelegatedCodeAddress (Jaune.State.get s.world.state _).code = none
      rw [h.world]
      exact hnd)
    hdepth (by rw [h.memory]; exact hext)
    (by
      show ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses + ext ≤
        s.machine.gasLeft
      rw [price, h.gas]
      omega)
    hq
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state] at hs
  rw [h.memory, h.world] at hs
  exact hs

/-- The access price of a callee: warm 100, cold 2600. -/
theorem staticcall_access (a : Address) (warm : AddressSet) :
    pragueGasSchedule.accessCost a warm = if a ∈ warm then 100 else 2600 := rfl

/-- The caller waiting for its child, as a walk's state. -/
theorem Sh.checkpoint {s : Frame.State} {S T : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s T m G c) (callee : Address) {paid : Nat} (hg : c + paid ≤ G)
    (ranges : List (Nat × Nat)) :
    Sh W (callCheckpoint s callee S paid ranges) S (m.extends ranges) G (c + paid) := by
  refine ⟨rfl, ?_, ?_, hg, h.world⟩
  · change s.machine.memory.extends ranges = _
    rw [h.memory]
  · change s.machine.gasLeft - paid = _
    rw [h.gas, Nat.sub_sub]

/-! ### What the caller resumes with -/

theorem resumeCaller_of_resume {rules : ForkRules} {child : Frame} {pending : Pending}
    {r : Frame.Result} {t : Frame.State}
    (resumed : resume rules pending child.checkpoint r = .ok (.ok t)) :
    resumeCaller rules child pending (.ok r) = .ok t := by
  unfold resumeCaller
  dsimp only
  rw [resumed]

/-- After a success: flag 1, the output in the window, all of it as return data,
the child's world, and the child's unspent gas back. -/
theorem Sh.resume_success {child : Frame} {S : List U256} {m : Memory} {G c oi os left : Nat}
    {out : Bytes} {meter : StateGasMeter} {V : World} {sub : Substate} {trail : Trail}
    (legacy : ctx.block.rules.stateGas = none)
    (h : Sh W child.checkpoint S m G c) (room : S.length < 1024) (fits : left ≤ c) :
    ∃ t, resumeCaller ctx.block.rules child ⟨.call oi os, false⟩
        (.ok (.success out left meter V sub trail)) = .ok t ∧
      Sh V t (1 :: S) (m.write oi (out.take os)) G (c - left) ∧
      t.machine.returnData = out ∧
      t.substate = child.checkpoint.substate.absorb ctx.block.rules sub := by
  have settled := Jaune.resume_success ctx.block.rules ⟨.call oi os, false⟩ child.checkpoint out left meter V
    sub trail (by rw [h.stack]; exact room) (by rw [legacy]; intro impossible; cases impossible)
  have le := h.le
  refine ⟨_, resumeCaller_of_resume settled, ?_, ?_, rfl⟩
  · simp only [returnedMachine, absorbMeters, legacy, finishTarget]
    refine ⟨congrArg (1 :: ·) h.stack, ?_, ?_, by omega, rfl⟩
    · dsimp only [Frame.Result.output]
      rw [h.memory]
    · change child.checkpoint.machine.gasLeft + left = _
      rw [h.gas]
      omega
  · simp only [returnedMachine, absorbMeters, legacy, finishTarget]
    rfl

private theorem resume_failure {child : Frame} {S : List U256} {m : Memory} {G c oi os left : Nat}
    {r : Frame.Result} (failed : r.failed = true) (gas : r.gasLeft = left)
    (legacy : ctx.block.rules.stateGas = none)
    (h : Sh W child.checkpoint S m G c) (room : S.length < 1024) (fits : left ≤ c) :
    ∃ t, resumeCaller ctx.block.rules child ⟨.call oi os, false⟩ (.ok r) = .ok t ∧
      Sh W t (0 :: S) (m.write oi (r.output.take os)) G (c - left) ∧
      t.machine.returnData = r.output ∧
      t.substate = child.checkpoint.substate.keepTouch r.trail := by
  have settled := Jaune.resume_failed ctx.block.rules ⟨.call oi os, false⟩ child.checkpoint r failed
    (by rw [h.stack]; exact room) (by rw [legacy]; intro impossible; cases impossible)
  have machine := returnedMachine_failed_call ctx.block.rules ⟨.call oi os, false⟩
    child.checkpoint.machine r rfl failed
  have le := h.le
  rw [machine] at settled
  simp only [legacy] at settled
  refine ⟨_, resumeCaller_of_resume settled, ⟨congrArg (0 :: ·) h.stack, ?_, ?_, by omega,
    h.world⟩, rfl, rfl⟩
  · dsimp only
    rw [h.memory]
  · change child.checkpoint.machine.gasLeft + r.gasLeft = _
    rw [h.gas, gas]
    omega

/-- After a revert: flag 0, the revert data in the window and as return data, the
caller's own world, and the child's unspent gas back. -/
theorem Sh.resume_revert {child : Frame} {S : List U256} {m : Memory} {G c oi os left : Nat}
    {out : Bytes} {meter : StateGasMeter} {trail : Trail}
    (legacy : ctx.block.rules.stateGas = none)
    (h : Sh W child.checkpoint S m G c) (room : S.length < 1024) (fits : left ≤ c) :
    ∃ t, resumeCaller ctx.block.rules child ⟨.call oi os, false⟩
        (.ok (.revert out left meter trail)) = .ok t ∧
      Sh W t (0 :: S) (m.write oi (out.take os)) G (c - left) ∧
      t.machine.returnData = out ∧
      t.substate = child.checkpoint.substate.keepTouch trail :=
  resume_failure rfl rfl legacy h room fits

/-- After an exceptional halt: flag 0, empty return data, untouched window, the
caller's own world, and nothing back of the gas the child was given. -/
theorem Sh.resume_halt {child : Frame} {S : List U256} {m : Memory} {G c oi os : Nat}
    {reason : ExceptionalHalt} {meter : StateGasMeter} {trail : Trail}
    (legacy : ctx.block.rules.stateGas = none)
    (h : Sh W child.checkpoint S m G c) (room : S.length < 1024) :
    ∃ t, resumeCaller ctx.block.rules child ⟨.call oi os, false⟩
        (.ok (.halt reason meter trail)) = .ok t ∧
      Sh W t (0 :: S) m G c ∧ t.machine.returnData = [] ∧
      t.substate = child.checkpoint.substate.keepTouch trail := by
  obtain ⟨t, resumed, shape, reply, sub⟩ := resume_failure (oi := oi) (os := os)
    (r := .halt reason meter trail) rfl rfl legacy h room (Nat.zero_le c)
  refine ⟨t, resumed, ?_, reply, sub⟩
  have empty : m.write oi (([] : Bytes).take os) = m := by
    rw [List.take_nil]
    rfl
  change Sh W t (0 :: S) (m.write oi (([] : Bytes).take os)) G (c - 0) at shape
  rwa [empty] at shape

/-! ### A call that finishes at entry -/

/-- The step at `r` opens `child`, which finishes at entry with `result`, and the
caller goes on at the next instruction from `t`. -/
def CallDone (r : Frame.Running) (child : Frame) (result : Frame.Result) (t : Frame.State) : Prop :=
  ∃ pending, step r = .ok (.spawn child pending (r.pc + 1)) ∧ enter child = .done (.ok result) ∧
    resumeCaller r.context.block.rules child pending (.ok result) = .ok t

/-- A walk goes on across a call that finishes at entry. -/
theorem CallDone.reach {r : Frame.Running} {child : Frame} {result : Frame.Result} {t : Frame.State}
    (done : CallDone r child result t) (rest : ReachAny ⟨r.pc + 1, r.context, t⟩ P) : ReachAny r P := by
  obtain ⟨_, spawn, entered, resumed⟩ := done
  obtain ⟨last, ⟨path⟩, holds⟩ := rest
  exact ⟨last, ⟨.callDone spawn entered resumed path⟩, holds⟩

/-- Across a call to `callee` the caller kept its world, logs and refund, and
warmed the callee and nothing else. -/
structure CallQuiet (s t : Frame.State) (callee : Address) : Prop where
  world : t.world = s.world
  logs : t.substate.logs = s.substate.logs
  refund : t.substate.refund = s.substate.refund
  addresses : ∀ a, a ∈ t.accessedAddresses ↔ a = callee ∨ a ∈ s.accessedAddresses
  keys : ∀ k, k ∈ t.accessedStorageKeys ↔ k ∈ s.accessedStorageKeys

theorem mem_callCheckpoint {s : Frame.State} {callee : Address} {rest : List U256} {cost : Nat}
    {ranges : List (Nat × Nat)} {a : Address} :
    a ∈ (callCheckpoint s callee rest cost ranges).accessedAddresses ↔
      a = callee ∨ a ∈ s.accessedAddresses := by
  refine Std.HashSet.mem_insert.trans (or_congr_left ?_)
  rw [beq_iff_eq]
  exact eq_comm

end Blanc.Lift
