import Blanc.Lift.SpineCall
import Blanc.Chain.CodeHistoryRoute

/-! # The reply at a DELEGATECALL instruction

STATICCALL and DELEGATECALL read the same six operands and set aside
the same memory. Match their checkpoints before reading the actual
delegated child's result. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

variable {ctx : CallContext} {s : Frame.State} {gas target ii size oi os : U256}
  {rest : List U256}

private def Aligned (sender : Address) (left right : MessageOp.Outcome) : Prop :=
  match left with
  | .done r => right = .done r
  | .spawn f p => ∃ g, right = .spawn g p ∧
      g.checkpoint = f.checkpoint ∧ g.message.context.calldata = f.message.context.calldata ∧
      f.message.context.caller = sender

/-- Before state gas, the two instructions have identical preflight
and memory handling. Their messages differ in caller and value. -/
private theorem paired (rules : ctx.block.rules.stateGas = none)
    (args : s.stack = gas :: target :: ii :: size :: oi :: os :: rest) :
    Aligned ctx.caller (MessageOp.step ctx s .delegatecall) (MessageOp.step ctx s .staticcall) := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at args
  subst operands
  simp only [MessageOp.step, rules, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine]
  split
  · rfl
  · simp only [prepareCall.step, pure, Except.pure, MessageOp.Outcome.ofExcept]
    split
    · have done (e : Except (ExceptionalHalt × Frame.State) Frame.State) :
          Aligned ctx.caller
            (MessageOp.Outcome.ofExcept (do let a ← e; pure (.done (.ok a))))
            (MessageOp.Outcome.ofExcept (do let a ← e; pure (.done (.ok a)))) := by
        cases e <;> rfl
      exact done _
    · exact ⟨_, rfl, rfl, rfl, rfl⟩

private theorem refused {s' : Frame.State} (rules : ctx.block.rules.stateGas = none)
    (args : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (done : MessageOp.step ctx s .delegatecall = .done (.ok s')) :
    s'.stack = 0 :: rest := by
  have pair := paired rules args
  rw [done] at pair
  exact (message_step_done_eq_of_staticcall args rules pair).2

/-- A delegated message keeps the sender and reads exactly the input
slice selected by the two input operands. -/
theorem delegateInputs {f : Frame} {p : Pending} (rules : ctx.block.rules.stateGas = none)
    (args : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (spawn : MessageOp.step ctx s .delegatecall = .spawn f p) :
    f.message.context.caller = ctx.caller ∧
    f.message.context.calldata = (s.memory.read ii.toNat size.toNat).1 ∧
    f.checkpoint.stack = rest ∧
    f.checkpoint.memory = s.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)] ∧
    p.target = .call oi.toNat os.toNat := by
  have pair := paired rules args
  rw [spawn] at pair
  unfold Aligned at pair
  obtain ⟨g, step, cp, data, caller⟩ := pair
  obtain ⟨_, _, _, _, cd, _, _, stack, memory, tgt⟩ := message_step_spawn_eq_of_staticcall args rules step
  rw [← cp, ← data]
  exact ⟨caller, cd, stack, memory, tgt⟩

private theorem resumed {r : Frame.Running} {p : Pending} {pc : Nat}
    {sp : Spawn} {s' : Frame.State}
    (stepEq : step r = .ok (.spawn sp.child p pc))
    (op : r.getOp = some (.next (.message .delegatecall)))
    (rules : r.context.block.rules.stateGas = none)
    (args : r.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (resume : resumeCaller r.context.block.rules sp.child p sp.result = .ok s') :
    s'.stack = 0 :: rest ∨
      (MessageOp.step r.context r.state .delegatecall = .spawn sp.child p ∧
       sp.child.message.context.calldata = (r.state.memory.read ii.toNat size.toNat).1 ∧
       s'.stack = 1 :: rest ∧
       s'.memory = (r.state.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write
         oi.toNat (s'.machine.returnData.take os.toNat) ∧
       ∃ g meter sub trail, sp.result = .ok (.success s'.machine.returnData g meter s'.world sub trail)) := by
  obtain ⟨kind, eq, spawn⟩ := spawn_opcode stepEq
  rw [op] at eq
  cases eq
  obtain ⟨_, data, stack, memory, tgt⟩ := delegateInputs rules args spawn
  obtain ⟨v, result, hr⟩ := resumeCaller_ok resume
  rcases resume_call_result rules tgt hr with
    ⟨_, failed, _⟩ | ⟨out, g, meter, w, sub, trail, rfl, ok, world, rd, mem⟩
  · exact Or.inl (by rw [failed, stack])
  exact .inr ⟨spawn, data, by rw [ok, stack], by rw [mem, memory, rd],
    g, meter, sub, trail, by rw [rd, world]; exact result⟩

/-- A positive status identifies the exact successful child, input
and memory copy, including a reply longer than the caller's buffer. -/
theorem delegateReply {x y : Frame.Run.Node}
    (op : x.start.getOp = some (.next (.message .delegatecall)))
    (next : x.parentNext = some y) (rules : x.start.context.block.rules.stateGas = none)
    (args : x.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest) :
    y.start.state.stack = 0 :: rest ∨
      ∃ sp p, nodeSpawn x = some sp ∧
        MessageOp.step x.start.context x.start.state .delegatecall = .spawn sp.child p ∧
        sp.child.message.context.calldata = (x.start.state.memory.read ii.toNat size.toNat).1 ∧
        y.start.state.stack = 1 :: rest ∧
        y.start.state.memory = (x.start.state.memory.extends [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write
          oi.toNat (y.start.state.machine.returnData.take os.toNat) ∧
        ∃ g meter sub trail, sp.result = .ok (.success y.start.state.machine.returnData g meter
          y.start.state.world sub trail) := by
  rcases x with ⟨r, out, run⟩
  change r.getOp = _ at op
  cases run with
  | next hs tail =>
    cases Option.some.inj next
    have forward := Except.ok.inj ((step_of_next op).symm.trans hs)
    simp only [NextOp.step] at forward
    left
    apply refused rules args
    cases msg : MessageOp.step r.context r.state .delegatecall with
    | spawn => rw [msg] at forward; cases forward
    | done res =>
      rw [msg] at forward
      cases res with
      | error err => cases err; cases forward
      | ok state => cases forward; rfl
  | callRan hs he child hr tail | callDone hs he hr tail =>
    cases Option.some.inj next
    generalize h : nodeSpawn _ = spawn
    cases spawn with
    | none => cases h
    | some sp =>
      cases h
      exact (resumed (sp := _) hs op rules args hr).imp_right (fun ok => ⟨_, _, rfl, ok⟩)
  | halt | callDoneEnd | callRanEnd => cases next

end Blanc.Lift
