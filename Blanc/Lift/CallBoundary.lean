import Blanc.Lift.FrameBridge
import Blanc.Lift.StepFacts
import Jaune.MessageCall.ResumeFacts
import Jaune.MessageCall.SpawnFacts

/-!
# Call-boundary world, calldata, and return-result extraction over `StepIn`

Connects lifted `.staticcall` and `.call` steps (`StepIn T ctx s (.message op) s'`) to Jaune's
`Frame.Run.calls T.run`, exact calldata slices, and `resume_success`/`resume_failed` world
transitions, plus the explicit `StaticWorldPreserved` parameter for static calls.
-/

namespace Blanc.Lift

open Jaune

/-- World storage and transient-storage preservation across a call boundary (for static calls). -/
def StaticWorldPreserved (c : Frame.Run.Call) (w_out : World) : Prop :=
  (∀ a k, (w_out.state.get a).storage.get k = (c.child.enteredWorld.state.get a).storage.get k) ∧
  w_out.transientStorage = c.child.enteredWorld.transientStorage

/-- Every succeeding static call in `T`'s call tree preserves persistent storage values and
transient storage relative to its entered world. -/
def AllStaticWorldPreserved (T : Frame.Run.Node) : Prop :=
  ∀ c ∈ Frame.Run.calls T.run, c.child.message.context.isStatic = true →
    ∀ out gas sg w' sub trail,
      c.result = .ok (.success out gas sg w' sub trail) → StaticWorldPreserved c w'

private theorem resumeCaller_unwrap {rules : ForkRules} {child : Frame} {pending : Pending}
    {res : Except Fault Frame.Result} {s' : Frame.State}
    (h : resumeCaller rules child pending res = .ok s') :
    ∃ r : Frame.Result, res = .ok r ∧ resume rules pending child.checkpoint r = .ok (.ok s') := by
  cases res with
  | error f => cases h
  | ok r =>
    dsimp only [resumeCaller] at h
    cases hr : resume rules pending child.checkpoint r with
    | error f => rw [hr] at h; cases h
    | ok x =>
      rw [hr] at h
      cases x with
      | error e => cases e; cases h
      | ok st =>
        rw [Except.ok.inj h] at hr
        exact ⟨r, rfl, hr⟩

private theorem resume_room_of_ok {rules : ForkRules} {p : Pending} {saved : Frame.State}
    {r : Frame.Result} {s' : Frame.State} (h : resume rules p saved r = .ok (.ok s')) :
    saved.machine.stack.length < 1024 := by
  by_contra hroom
  unfold resume at h
  simp only [absorbMeters_stack, hroom, ↓reduceIte, bind, Except.bind, pure, Except.pure] at h
  repeat' split at h
  all_goals simp only [Except.ok.injEq, reduceCtorEq] at h

private theorem charge_world {pre post : Frame.State} {cost : Nat}
    (h : pre.chargeGas cost = .ok post) :
    post.world = pre.world ∧ post.stack = pre.stack ∧ post.memory = pre.memory := by
  unfold Frame.State.chargeGas Frame.State.liftMachine Machine.chargeGas at h
  split at h
  · cases h
  · rename_i m hc
    have hs := Except.ok.inj h
    subst hs
    split at hc
    · cases hc
    · have hm := Except.ok.inj hc
      subst hm
      exact ⟨rfl, rfl, rfl⟩

private theorem push_world {pre post : Frame.State} {v : U256}
    (h : pre.push v = .ok post) :
    post.world = pre.world ∧ post.stack = v :: pre.stack ∧ post.memory = pre.memory := by
  unfold Frame.State.push Frame.State.liftMachine Machine.push at h
  by_cases hroom : pre.machine.stack.length < 1024
  · simp only [hroom, ↓reduceIte, Except.ok.injEq] at h
    subst h
    exact ⟨rfl, rfl, rfl⟩
  · simp only [hroom, ↓reduceIte, reduceCtorEq] at h

private theorem accessDelegation_world (rules : ForkRules) (s : Frame.State) (a : Address) :
    let r := ForkRules.accessDelegation rules s a
    r.2.2.2.2.world = s.world ∧ r.2.2.2.2.stack = s.stack ∧ r.2.2.2.2.memory = s.memory := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩

private theorem ofExcept_bind_done_ne_spawn {α : Type}
    {e : Except (ExceptionalHalt × Frame.State) α}
    {f : α → Frame.State} {c : Frame} {p : Pending} :
    MessageOp.Outcome.ofExcept (do let x ← e; pure (.done (.ok (f x)))) ≠ .spawn c p := by
  cases e <;> intro h <;> cases h

theorem message_step_done_eq_of_staticcall {ctx : CallContext} {s s' : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (hd : MessageOp.step ctx s .staticcall = .done (.ok s')) :
    s'.world = s.world ∧ s'.stack = (0 : U256) :: rest := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hd
  split at hd
  · cases hd
  · rename_i v charge
    obtain ⟨hw_c, hs_c, _⟩ := charge_world charge
    have hw_a := accessDelegation_world ctx.block.rules
      (match ctx.block.rules.access with
        | .eip2929 => ((Frame.State.mk ⟨rest, memory, gasLeft, stateGas, returnData⟩
              world substate trail)
            |>.addAccessedAddress target.toAddress)
        | .flat _ => Frame.State.mk ⟨rest, memory, gasLeft, stateGas, returnData⟩
            world substate trail)
      target.toAddress
    have hw_v : v.world = world := by
      refine hw_c.trans (hw_a.1.trans ?_)
      cases ctx.block.rules.access <;> rfl
    have hs_v : v.stack = rest := by
      refine hs_c.trans (hw_a.2.1.trans ?_)
      cases ctx.block.rules.access <;> rfl
    simp only [prepareCall.step] at hd
    split at hd
    · simp only [MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure] at hd
      split at hd
      · cases hd
      · rename_i hp
        split at hp
        · cases hp
        · rename_i pushed hpush
          cases hp; cases hd
          obtain ⟨hw_p, hs_p, _⟩ := push_world hpush
          exact ⟨hw_p.trans hw_v, by rw [hs_p, ← hs_v]; rfl⟩
    · cases hd

theorem message_step_spawn_eq_of_staticcall {ctx : CallContext} {s : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256}
    {child : Frame} {pending : Pending}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (hsp : MessageOp.step ctx s .staticcall = .spawn child pending) :
    child.message.kind = .call ∧
      child.message.context.isStatic = true ∧ child.message.context.value = 0 ∧
      child.message.context.recipient = target.toAddress ∧
      child.message.context.calldata = (s.memory.read ii.toNat size.toNat).1 ∧
      child.enteredWorld = s.world ∧
      child.checkpoint.world = s.world ∧
      child.checkpoint.stack = rest ∧
      child.checkpoint.memory = s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)] ∧
      pending.target = .call oi.toNat os.toNat := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hsp
  split at hsp
  · cases hsp
  · rename_i v charge
    obtain ⟨hw_c, hs_c, hm_c⟩ := charge_world charge
    have hw_a := accessDelegation_world ctx.block.rules
      (match ctx.block.rules.access with
        | .eip2929 => ((Frame.State.mk ⟨rest, memory, gasLeft, stateGas, returnData⟩
              world substate trail)
            |>.addAccessedAddress target.toAddress)
        | .flat _ => Frame.State.mk ⟨rest, memory, gasLeft, stateGas, returnData⟩
            world substate trail)
      target.toAddress
    have hw_v : v.world = world := by
      refine hw_c.trans (hw_a.1.trans ?_)
      cases ctx.block.rules.access <;> rfl
    have hs_v : v.stack = rest := by
      refine hs_c.trans (hw_a.2.1.trans ?_)
      cases ctx.block.rules.access <;> rfl
    have hm_v : v.memory = memory := by
      refine hm_c.trans (hw_a.2.2.trans ?_)
      cases ctx.block.rules.access <;> rfl
    simp only [prepareCall.step] at hsp
    split at hsp
    · exact absurd hsp ofExcept_bind_done_ne_spawn
    · cases hsp
      refine ⟨rfl, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · simp only [callMessage, Bool.true_or]
      · simp only [callMessage, Frame.State.withReturnData, Frame.State.withMachine,
          Frame.State.memory, Machine.extendMemoryForAccesses, Memory.read, Memory.extends]
        change (v.memory.data).sliceD ii.toNat size.toNat 0 = memory.data.sliceD ii.toNat size.toNat 0
        rw [show v.memory.data = memory.data from congrArg Memory.data hm_v]
      · exact hw_v
      · exact hw_v
      · exact hs_v
      · simp only [Frame.State.withReturnData, Frame.State.withMachine, Frame.State.memory,
          Machine.extendMemoryForAccesses]
        exact congrArg (fun m : Memory => m.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)])
          hm_v

/-- A CALL returning immediately without a child pushes the failure flag. -/
theorem message_step_done_eq_of_call {ctx : CallContext} {s s' : Frame.State}
    {gas target value ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (hd : MessageOp.step ctx s .call = .done (.ok s')) :
    s'.world = s.world ∧ s'.stack = (0 : U256) :: rest := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hd
  split at hd
  · cases hd
  · rename_i v charge
    obtain ⟨hw_c, hs_c, _⟩ := charge_world charge
    have hw_a := accessDelegation_world ctx.block.rules
      (match ctx.block.rules.access with
        | .eip2929 => ((Frame.State.mk ⟨rest, memory, gasLeft, stateGas, returnData⟩
              world substate trail)
            |>.addAccessedAddress target.toAddress)
        | .flat _ => Frame.State.mk ⟨rest, memory, gasLeft, stateGas, returnData⟩
            world substate trail)
      target.toAddress
    have hw_v : v.world = world := by
      refine hw_c.trans (hw_a.1.trans ?_)
      cases ctx.block.rules.access <;> rfl
    have hs_v : v.stack = rest := by
      refine hs_c.trans (hw_a.2.1.trans ?_)
      cases ctx.block.rules.access <;> rfl
    split at hd
    · cases hd
    · split at hd
      · simp only [MessageOp.Outcome.ofExcept, pure, Except.pure] at hd
        split at hd
        · cases hd
        · rename_i hp
          split at hp
          · cases hp
          · rename_i pushed hpush
            cases hp; cases hd
            obtain ⟨hw_p, hs_p, _⟩ := push_world hpush
            exact ⟨hw_p.trans hw_v, by rw [hs_p, ← hs_v]; rfl⟩
      · simp only [prepareCall.step] at hd
        split at hd
        · simp only [MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure] at hd
          split at hd
          · cases hd
          · rename_i hp
            split at hp
            · cases hp
            · rename_i pushed hpush
              cases hp; cases hd
              obtain ⟨hw_p, hs_p, _⟩ := push_world hpush
              exact ⟨hw_p.trans hw_v, by rw [hs_p, ← hs_v]; rfl⟩
        · cases hd

/-- The child and checkpoint produced by a `CALL` spawn on a fork without state gas. -/
theorem message_step_spawn_eq_of_call {ctx : CallContext} {s : Frame.State}
    {gas target value ii size oi os : U256} {rest : List U256}
    {child : Frame} {pending : Pending}
    (hs : s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (hsp : MessageOp.step ctx s .call = .spawn child pending) :
    child.message.kind = .call ∧
      child.message.context.isStatic = ctx.isStatic ∧
      child.message.context.caller = ctx.recipient ∧
      child.message.context.recipient = target.toAddress ∧
      child.message.context.value = value ∧
      child.message.context.calldata = (s.memory.read ii.toNat size.toNat).1 ∧
      child.enteredWorld = s.world ∧
      child.checkpoint.world = s.world ∧
      child.checkpoint.stack = rest ∧
      child.checkpoint.memory = s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)] ∧
      pending.target = .call oi.toNat os.toNat := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at hsp
  split at hsp
  · cases hsp
  · rename_i v charge
    obtain ⟨hw_c, hs_c, hm_c⟩ := charge_world charge
    have hw_a := accessDelegation_world ctx.block.rules
      (match ctx.block.rules.access with
        | .eip2929 => ((Frame.State.mk ⟨rest, memory, gasLeft, stateGas, returnData⟩
              world substate trail)
            |>.addAccessedAddress target.toAddress)
        | .flat _ => Frame.State.mk ⟨rest, memory, gasLeft, stateGas, returnData⟩
            world substate trail)
      target.toAddress
    have hw_v : v.world = world := by
      refine hw_c.trans (hw_a.1.trans ?_)
      cases ctx.block.rules.access <;> rfl
    have hs_v : v.stack = rest := by
      refine hs_c.trans (hw_a.2.1.trans ?_)
      cases ctx.block.rules.access <;> rfl
    have hm_v : v.memory = memory := by
      refine hm_c.trans (hw_a.2.2.trans ?_)
      cases ctx.block.rules.access <;> rfl
    split at hsp
    · cases hsp
    · split at hsp
      · exact absurd hsp ofExcept_bind_done_ne_spawn
      · simp only [prepareCall.step] at hsp
        split at hsp
        · exact absurd hsp ofExcept_bind_done_ne_spawn
        · cases hsp
          refine ⟨rfl, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, rfl⟩
          · simp only [callMessage, Bool.false_or]
          · simp only [callMessage, Frame.State.withReturnData, Frame.State.withMachine,
              Frame.State.memory, Machine.extendMemoryForAccesses, Memory.read, Memory.extends]
            change (v.memory.data).sliceD ii.toNat size.toNat 0 = memory.data.sliceD ii.toNat size.toNat 0
            rw [show v.memory.data = memory.data from congrArg Memory.data hm_v]
          · exact hw_v
          · exact hw_v
          · exact hs_v
          · simp only [Frame.State.withReturnData, Frame.State.withMachine, Frame.State.memory,
              Machine.extendMemoryForAccesses]
            exact congrArg (fun m : Memory => m.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)])
              hm_v

/-- The CALL status, world and returned bytes after resuming from the child. -/
theorem resume_call_result {rules : ForkRules} {pending : Pending} {cp s' : Frame.State}
    {r : Frame.Result} {oi os : Nat}
    (hn : rules.stateGas = none) (htgt : pending.target = .call oi os)
    (hr : resume rules pending cp r = .ok (.ok s')) :
    (r.failed = true ∧ s'.stack = (0 : U256) :: cp.stack ∧ s'.world = cp.world) ∨
      ∃ out gasLeft sg w' sub trail,
        r = .success out gasLeft sg w' sub trail ∧
        s'.stack = (1 : U256) :: cp.stack ∧
        s'.world = w' ∧
        s'.machine.returnData = out ∧
        s'.memory = cp.memory.write oi (out.take os) := by
  have hroom := resume_room_of_ok hr
  have hcom : rules.stateGas.isSome → r.failed = false → r.stateGas.committedSpill = 0 := fun h _ => by
    rw [hn] at h; cases h
  cases r with
  | success out gasLeft sg w' sub trail =>
    rw [resume_success rules pending cp out gasLeft sg w' sub trail hroom (hcom · rfl)] at hr
    injection hr with hr1
    injection hr1 with hs'
    subst hs'
    refine .inr ⟨out, gasLeft, sg, w', sub, trail, rfl, ?_, rfl, ?_, ?_⟩
    · simp only [Frame.State.stack, returnedMachine, finishTarget, htgt,
        ReturnTarget.status, absorbMeters_stack]
    · simp only [returnedMachine, finishTarget, htgt, absorbMeters, hn, Frame.Result.output]
    · simp only [Frame.State.memory, returnedMachine, finishTarget, htgt,
        absorbMeters, hn, Frame.Result.output]
  | revert out gasLeft sg tr =>
    rw [resume_failed rules pending cp (.revert out gasLeft sg tr) rfl hroom
      (fun h => by rw [hn] at h; cases h)] at hr
    injection hr with hr1
    injection hr1 with hs'
    subst hs'
    refine .inl ⟨rfl, ?_, rfl⟩
    simp only [Frame.State.stack, returnedMachine, finishTarget, htgt,
      ReturnTarget.status, absorbMeters_stack]
  | halt reason sg tr =>
    rw [resume_failed rules pending cp (.halt reason sg tr) rfl hroom
      (fun h => by rw [hn] at h; cases h)] at hr
    injection hr with hr1
    injection hr1 with hs'
    subst hs'
    refine .inl ⟨rfl, ?_, rfl⟩
    simp only [Frame.State.stack, returnedMachine, finishTarget, htgt,
      ReturnTarget.status, absorbMeters_stack]

/-- Extract spawned `STATICCALL` details, return data, memory output write, and world transition
across a lifted `StepIn T ctx s (.message .staticcall) s'`. -/
theorem stepIn_staticcall_effects {T : Frame.Run.Node} {ctx : CallContext} {s s' : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (h : StepIn T ctx s (.message .staticcall) s') :
    (s'.stack = (0 : U256) :: rest ∧ s'.world = s.world) ∨
      ∃ c ∈ Frame.Run.calls T.run,
        c.site.node.start.context = ctx ∧
        c.child.message.kind = .call ∧
        c.child.message.context.isStatic = true ∧
        c.child.message.context.recipient = target.toAddress ∧
        c.child.message.context.calldata = (s.memory.read ii.toNat size.toNat).1 ∧
        c.child.enteredWorld = s.world ∧
        ∃ out gasLeft sg w' sub trail,
          c.result = .ok (.success out gasLeft sg w' sub trail) ∧
          s'.stack = (1 : U256) :: rest ∧
          s'.world = w' ∧
          s'.machine.returnData = out ∧
          s'.memory = (s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write
            oi.toNat (out.take os.toNat) := by
  rcases h.next_or_call with ⟨pc, pc', hnext⟩ | ⟨c, hc, hctx, hst, pending, pc', hspawn, hres⟩
  · simp only [NextOp.step] at hnext
    rcases ho : MessageOp.step ctx s .staticcall with ex | ⟨child, p⟩ <;> rw [ho] at hnext
    · cases ex with
      | error e =>
        simp only [MessageOp.Outcome.toStep, Step.ofHalt, reduceCtorEq] at hnext
      | ok st =>
        simp only [MessageOp.Outcome.toStep, Step.ofHalt, Step.next.injEq] at hnext
        obtain ⟨_, hst_eq⟩ := hnext
        rw [hst_eq] at ho
        obtain ⟨hw, hstk⟩ := message_step_done_eq_of_staticcall hs hn ho
        exact .inl ⟨hstk, hw⟩
    · cases hnext
  · have hm : MessageOp.step ctx s .staticcall = .spawn c.child pending := by
      rw [← hctx, ← hst]
      simp only [NextOp.step] at hspawn
      cases ho : MessageOp.step c.site.node.start.context c.site.node.start.state .staticcall with
      | done ex => rw [ho] at hspawn; cases ex <;> cases hspawn
      | spawn ch p =>
        rw [ho] at hspawn
        injection hspawn with hch hp
        rw [hch, hp]
    obtain ⟨hk, hist, _, hrec, hcd, hew, hcpw, hcps, hcpm, htgt⟩ :=
      message_step_spawn_eq_of_staticcall hs hn hm
    obtain ⟨r, hcr, hr⟩ := resumeCaller_unwrap hres
    rcases resume_call_result hn htgt hr with ⟨_, hstk, hw⟩ |
        ⟨out, gasLeft, sg, w', sub, trail, rfl, hstk, hw, hrd, hmem⟩
    · exact .inl ⟨by rw [hstk, hcps], hw.trans hcpw⟩
    · exact .inr ⟨c, hc, hctx, hk, hist, hrec, hcd, hew,
        out, gasLeft, sg, w', sub, trail, hcr, by rw [hstk, hcps], hw, hrd, by rw [hmem, hcpm]⟩

/-- Extract spawned `CALL` details (including both committing and reverted children, via
`resume_success` / `resume_failed`) across a lifted `StepIn T ctx s (.message .call) s'`. -/
theorem stepIn_call_effects {T : Frame.Run.Node} {ctx : CallContext} {s s' : Frame.State}
    {gas target value ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (h : StepIn T ctx s (.message .call) s') :
    (s'.stack = (0 : U256) :: rest ∧ s'.world = s.world) ∨
      ∃ c ∈ Frame.Run.calls T.run,
        c.site.node.start.context = ctx ∧
        c.child.message.kind = .call ∧
        c.child.message.context.isStatic = ctx.isStatic ∧
        c.child.message.context.caller = ctx.recipient ∧
        c.child.message.context.recipient = target.toAddress ∧
        c.child.message.context.value = value ∧
        c.child.message.context.calldata = (s.memory.read ii.toNat size.toNat).1 ∧
        c.child.enteredWorld = s.world ∧
        ∃ out gasLeft sg w' sub trail,
          c.result = .ok (.success out gasLeft sg w' sub trail) ∧
          s'.stack = (1 : U256) :: rest ∧
          s'.world = w' ∧
          s'.machine.returnData = out ∧
          s'.memory = (s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write
            oi.toNat (out.take os.toNat) := by
  rcases h.next_or_call with ⟨pc, pc', hnext⟩ | ⟨c, hc, hctx, hst, pending, pc', hspawn, hres⟩
  · simp only [NextOp.step] at hnext
    rcases ho : MessageOp.step ctx s .call with ex | ⟨child, p⟩ <;> rw [ho] at hnext
    · cases ex with
      | error e =>
        simp only [MessageOp.Outcome.toStep, Step.ofHalt, reduceCtorEq] at hnext
      | ok st =>
        simp only [MessageOp.Outcome.toStep, Step.ofHalt, Step.next.injEq] at hnext
        obtain ⟨_, hst_eq⟩ := hnext
        rw [hst_eq] at ho
        obtain ⟨hw, hstk⟩ := message_step_done_eq_of_call hs hn ho
        exact .inl ⟨hstk, hw⟩
    · cases hnext
  · have hm : MessageOp.step ctx s .call = .spawn c.child pending := by
      rw [← hctx, ← hst]
      simp only [NextOp.step] at hspawn
      cases ho : MessageOp.step c.site.node.start.context c.site.node.start.state .call with
      | done ex => rw [ho] at hspawn; cases ex <;> cases hspawn
      | spawn ch p =>
        rw [ho] at hspawn
        injection hspawn with hch hp
        rw [hch, hp]
    obtain ⟨hk, hist, hcal, hrec, hval, hcd, hew, hcpw, hcps, hcpm, htgt⟩ :=
      message_step_spawn_eq_of_call hs hn hm
    obtain ⟨r, hcr, hr⟩ := resumeCaller_unwrap hres
    rcases resume_call_result hn htgt hr with ⟨_, hstk, hw⟩ |
        ⟨out, gasLeft, sg, w', sub, trail, rfl, hstk, hw, hrd, hmem⟩
    · exact .inl ⟨by rw [hstk, hcps], hw.trans hcpw⟩
    · exact .inr ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, hcd, hew,
        out, gasLeft, sg, w', sub, trail, hcr, by rw [hstk, hcps], hw, hrd, by rw [hmem, hcpm]⟩

/-- Variant of `stepIn_call_effects` that preserves the spawned `c ∈ Frame.Run.calls T.run`
even when the child fails (`flag = 0`), useful when tracking transfer allowances through
committing and rolling-back children uniformly. -/
theorem stepIn_call_spawn_or_refuse {T : Frame.Run.Node} {ctx : CallContext} {s s' : Frame.State}
    {gas target value ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none)
    (h : StepIn T ctx s (.message .call) s') :
    (s'.stack = (0 : U256) :: rest ∧ s'.world = s.world) ∨
      ∃ c ∈ Frame.Run.calls T.run,
        c.site.node.start.context = ctx ∧
        c.child.message.kind = .call ∧
        c.child.message.context.isStatic = ctx.isStatic ∧
        c.child.message.context.caller = ctx.recipient ∧
        c.child.message.context.recipient = target.toAddress ∧
        c.child.message.context.value = value ∧
        c.child.message.context.calldata = (s.memory.read ii.toNat size.toNat).1 ∧
        c.child.enteredWorld = s.world ∧
        ∃ r : Frame.Result,
          c.result = .ok r ∧
          ((r.failed = true ∧ s'.stack = (0 : U256) :: rest ∧ s'.world = s.world) ∨
            ∃ out gasLeft sg w' sub trail,
              r = .success out gasLeft sg w' sub trail ∧
              s'.stack = (1 : U256) :: rest ∧
              s'.world = w' ∧
              s'.machine.returnData = out ∧
              s'.memory = (s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write
                oi.toNat (out.take os.toNat)) := by
  rcases h.next_or_call with ⟨pc, pc', hnext⟩ | ⟨c, hc, hctx, hst, pending, pc', hspawn, hres⟩
  · simp only [NextOp.step] at hnext
    rcases ho : MessageOp.step ctx s .call with ex | ⟨child, p⟩ <;> rw [ho] at hnext
    · cases ex with
      | error e =>
        simp only [MessageOp.Outcome.toStep, Step.ofHalt, reduceCtorEq] at hnext
      | ok st =>
        simp only [MessageOp.Outcome.toStep, Step.ofHalt, Step.next.injEq] at hnext
        obtain ⟨_, hst_eq⟩ := hnext
        rw [hst_eq] at ho
        obtain ⟨hw, hstk⟩ := message_step_done_eq_of_call hs hn ho
        exact .inl ⟨hstk, hw⟩
    · cases hnext
  · have hm : MessageOp.step ctx s .call = .spawn c.child pending := by
      rw [← hctx, ← hst]
      simp only [NextOp.step] at hspawn
      cases ho : MessageOp.step c.site.node.start.context c.site.node.start.state .call with
      | done ex => rw [ho] at hspawn; cases ex <;> cases hspawn
      | spawn ch p =>
        rw [ho] at hspawn
        injection hspawn with hch hp
        rw [hch, hp]
    obtain ⟨hk, hist, hcal, hrec, hval, hcd, hew, hcpw, hcps, hcpm, htgt⟩ :=
      message_step_spawn_eq_of_call hs hn hm
    obtain ⟨r, hcr, hr⟩ := resumeCaller_unwrap hres
    refine .inr ⟨c, hc, hctx, hk, hist, hcal, hrec, hval, hcd, hew, r, hcr, ?_⟩
    rcases resume_call_result hn htgt hr with ⟨hf, hstk, hw⟩ |
        ⟨out, gasLeft, sg, w', sub, trail, rfl, hstk, hw, hrd, hmem⟩
    · exact .inl ⟨hf, by rw [hstk, hcps], hw.trans hcpw⟩
    · exact .inr ⟨out, gasLeft, sg, w', sub, trail, rfl, by rw [hstk, hcps], hw, hrd,
        by rw [hmem, hcpm]⟩

end Blanc.Lift
