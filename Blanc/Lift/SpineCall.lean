import Blanc.Lift.CallBoundary
import Blanc.Chain.SpineBridge

/-! # The child that supplied a CALL's successful return at a particular spine node -/

namespace Blanc.Lift

open Jaune Blanc.Chain

private theorem message_spawn_of_step {kind : MessageOp} {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hop : r.context.code.getOp r.pc = some (.next (.message kind)))
    (hstep : step r = .ok (.spawn child p pc)) :
    MessageOp.step r.context r.state kind = .spawn child p := by
  have eq := Except.ok.inj ((step_of_next hop).symm.trans hstep)
  dsimp only [NextOp.step] at eq
  cases hmsg : MessageOp.step r.context r.state kind with
  | done ex => rw [hmsg] at eq; cases ex with
               | error e => cases e; cases eq
               | ok st => cases eq
  | spawn child' p' => rw [hmsg] at eq; cases eq; rfl

private theorem messageNode_outcome {kind : MessageOp} {nd nx : Frame.Run.Node}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message kind)))
    (hn : nd.parentNext = some nx) :
    (MessageOp.step nd.start.context nd.start.state kind = .done (.ok nx.start.state)) ∨
    ∃ sp p, nodeSpawn nd = some sp ∧
      MessageOp.step nd.start.context nd.start.state kind = .spawn sp.child p ∧
      resumeCaller nd.start.context.block.rules sp.child p sp.result = .ok nx.start.state := by
  have inst := step_of_next hop
  rcases nd with ⟨r, out, run⟩
  cases run <;> simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hn
  all_goals obtain ⟨rfl⟩ := Option.some.inj hn
  case next h _ =>
    have hstep := Except.ok.inj (inst.symm.trans h)
    dsimp only [NextOp.step] at hstep
    cases hmsg : MessageOp.step r.context r.state kind with
    | done ex =>
      rw [hmsg] at hstep
      cases ex with
      | error e => cases e; cases hstep
      | ok st => cases hstep; exact .inl rfl
    | spawn child p => rw [hmsg] at hstep; cases hstep
  all_goals exact .inr ⟨_, _, rfl, message_spawn_of_step hop (by assumption), by assumption⟩

/-- A spawned child with a parent continuation either ran code or finished at entry. -/
theorem callNode_resumed_kind {site resumed : Frame.Run.Node} {sp : Spawn}
    (spawn : nodeSpawn site = some sp) (next : site.parentNext = some resumed) :
    IsCallNode site = true ∧ (IsRanCall site = true ∨ IsDoneCall site = true) := by
  rcases site with ⟨r, out, run⟩
  cases run with
  | next | halt => cases spawn
  | callRanEnd | callDoneEnd => cases next
  | callRan => exact ⟨rfl, .inl rfl⟩
  | callDone => exact ⟨rfl, .inr rfl⟩

/-- When CALL resumes with a nonzero flag, the child at this node returned the exact
bytes in the caller's return-data buffer and the world in its resumed state. -/
theorem callNode_success {nd nx : Frame.Run.Node} {gas target value ii size oi os flag : U256}
    {rest : List U256} (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)))
    (hn : nd.parentNext = some nx) (rules : nd.start.context.block.rules.stateGas = none)
    (args : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest)
    (returned : nx.start.state.stack = flag :: rest) (success : flag ≠ 0) :
    ∃ sp, nodeSpawn nd = some sp ∧ sp.child.message.kind = .call ∧
      sp.child.message.context.caller = nd.start.context.recipient ∧
      sp.child.message.context.recipient = target.toAddress ∧ sp.child.message.context.value = value ∧
      sp.child.message.context.calldata = (nd.start.state.memory.read ii.toNat size.toNat).1 ∧
      sp.child.enteredWorld = nd.start.state.world ∧ ∃ gasLeft meter sub trail,
      sp.result = .ok (.success nx.start.state.machine.returnData gasLeft meter nx.start.state.world sub trail) := by
  rcases messageNode_outcome hop hn with refused | ⟨sp, p, spawn, call, resume⟩
  · have st := (message_step_done_eq_of_call args rules refused).2
    exact (success (List.cons.inj (returned.symm.trans st)).1).elim
  obtain ⟨kind, _, caller, recipient, val, cd, entered, _, cpStack, _, tgt⟩ := message_step_spawn_eq_of_call args rules call
  obtain ⟨r, result, hr⟩ := resumeCaller_ok resume
  rcases resume_call_result rules tgt hr with ⟨_, st, _⟩ | ⟨out, gasLeft, meter, w, sub, trail, rfl, _, hw, rd, _⟩
  · rw [cpStack] at st
    exact (success (List.cons.inj (returned.symm.trans st)).1).elim
  · exact ⟨sp, spawn, kind, caller, recipient, val, cd, entered, gasLeft, meter, sub, trail, by rw [rd, hw]; exact result⟩

/-- The result of the STATICCALL at this exact spine node. A successful reply records
the child and the bytes copied to the caller's output area. -/
theorem staticCallNode_effects {site nx : Frame.Run.Node} {gas target ii size oi os : U256} {rest : List U256}
    (hop : site.start.getOp = some (.next (.message .staticcall))) (next : site.parentNext = some nx)
    (rules : site.start.context.block.rules.stateGas = none)
    (args : site.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest) :
    (nx.start.state.stack = 0 :: rest ∧ nx.start.state.world = site.start.state.world) ∨
      ∃ sp, nodeSpawn site = some sp ∧ sp.child.message.kind = .call ∧ sp.child.message.context.isStatic = true ∧
        sp.child.message.context.value = 0 ∧ sp.child.message.context.recipient = target.toAddress ∧
        sp.child.message.context.calldata = (site.start.state.memory.read ii.toNat size.toNat).1 ∧
        sp.child.enteredWorld = site.start.state.world ∧ nx.start.state.stack = 1 :: rest ∧
        nx.start.state.memory = (site.start.state.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write
          oi.toNat (nx.start.state.machine.returnData.take os.toNat) ∧
        ∃ g meter sub trail, sp.result = .ok (.success nx.start.state.machine.returnData g meter nx.start.state.world sub trail) := by
  rcases messageNode_outcome hop next with refused | ⟨sp, p, spawn, call, resume⟩
  · exact Or.inl (message_step_done_eq_of_staticcall args rules refused).symm
  obtain ⟨kind, static, val, recipient, data, entered, cpWorld, cpStack, cpMem, tgt⟩ :=
    message_step_spawn_eq_of_staticcall args rules call
  obtain ⟨r, result, hr⟩ := resumeCaller_ok resume
  rcases resume_call_result rules tgt hr with ⟨_, stack, world⟩ | ⟨out, g, meter, w, sub, trail, rfl, stack, world, rd, mem⟩
  · exact Or.inl ⟨by rw [stack, cpStack], world.trans cpWorld⟩
  · exact Or.inr ⟨sp, spawn, kind, static, val, recipient, data, entered, by rw [stack, cpStack],
      by rw [mem, cpMem, rd], g, meter, sub, trail, by rw [rd, world]; exact result⟩

end Blanc.Lift
