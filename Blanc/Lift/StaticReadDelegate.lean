import Blanc.Chain.DelegateOperand
import Blanc.Chain.NodeKindFacts
import Blanc.Chain.TransientKept
import Blanc.Lift.StaticReadFrame

/-! # Delegation to code that reads storage and makes only static calls

The target operand selects code at the current world. A direct target
with no delegation designator runs that code in the caller's context.
A refused call, success at entry, rollback and normal completion all
preserve storage and existing code. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

def StaticReadCode (code : ByteArray) : Prop :=
  ∀ {F : Frame.Run.Node}, F.start.context.code = code → F.start.pc = 0 → SpineAll StaticRead F

variable {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    {gas : U256} {target : Address} {rest : List U256} {code : ByteArray}

private theorem resumed (hs : step r = .ok (.spawn child p pc))
    (hop : r.getOp = some (.next (.message .delegatecall)))
    (legacy : r.context.block.rules.stateGas = none)
    (stack : r.state.machine.stack = gas :: target.toU256 :: rest)
    (source : r.state.world.state.getCode target = code)
    (direct : ¬ isValidDelegation code) (reader : StaticReadCode code)
    {res : Except Fault Frame.Result} {s : Frame.State}
    (run : enter child = .done res ∨
      ∃ cr raw, Nonempty (Frame.Run cr (.exit raw)) ∧ enter child = .run cr ∧
        res = raw >>= settle child)
    (resume : resumeCaller r.context.block.rules child p res = .ok s) :
    ReadsKept r.state.world s.world := by
  obtain ⟨op, eq, spawn⟩ := spawn_opcode hs
  rw [hop] at eq
  cases eq
  obtain ⟨kind, noTransfer, block⟩ := delegatecall_spawn_fields legacy spawn
  have routed := delegatecall_spawn_codeAddress legacy stack source direct spawn
  have selected := ((delegate_spawn_route hs legacy (.inl hop)).2 target routed).trans source
  have checkpoint := (checkpoint_call_world hs kind).1
  have unchanged : ∀ w, child.message.transfer child.checkpoint.world = .ok w →
      ReadsKept r.state.world w := by
    intro w moved
    simp only [Message.transfer, noTransfer, Bool.false_eq_true, false_and, ↓reduceIte,
      Except.ok.injEq] at moved
    subst w
    exact .of_state checkpoint
  obtain ⟨result, ok, world⟩ := resumeCaller_ok_world resume
  rw [world]
  cases result with
  | revert | halt => exact .of_state checkpoint
  | success out g meter post sub trail =>
    change ReadsKept _ post
    rcases run with done | ⟨cr, raw, ⟨t⟩, entered, result⟩
    · rw [ok] at done
      exact unchanged _ ((enter_call_world kind).2 _ _ _ _ _ _ done)
    · rw [ok] at result
      obtain ⟨e, rawExit, settled⟩ := Except.bind_eq_ok result.symm
      obtain ⟨data, fin, form⟩ := rawFinished_form (settle_success_rawFinished settled)
      cases Except.ok.inj form
      subst raw
      rw [(settle_world settled).1 kind]
      obtain ⟨entry, ctx, _⟩ := Frame.enterWith_run (f := child) (start := child.startState) entered
      have ops := reader (F := ⟨cr, _, t⟩) ((congrArg CallContext.code ctx).trans selected) entry
      have rules : cr.context.block.rules.stateGas = none := by rw [ctx, block]; exact legacy
      exact (unchanged _ ((enter_call_world kind).1 cr entered)).trans
        (reads_of_static_frame (F := ⟨cr, _, t⟩) ops rules rfl)

theorem reads_of_delegate_next {n nx : Frame.Run.Node}
    (op : n.start.getOp = some (.next (.message .delegatecall)))
    (legacy : n.start.context.block.rules.stateGas = none)
    (stack : n.start.state.machine.stack = gas :: target.toU256 :: rest)
    (source : n.start.state.world.state.getCode target = code)
    (direct : ¬ isValidDelegation code) (reader : StaticReadCode code)
    (next : n.parentNext = some nx) : ReadsKept n.start.state.world nx.start.state.world := by
  rcases n with ⟨r, e, t⟩
  change r.getOp = _ at op
  cases t with
  | next hs tail =>
    cases Option.some.inj next
    let R : State → TransientStorage → Prop := fun state _ => state = r.state.world.state
    have hm := @delegatecall_open_wk R r.context r.state rfl
    have kept := MessageOp.Outcome.toStep_wk
      (pc := r.pc + (NextOp.message .delegatecall).size) hm
    have forward := Except.ok.inj ((step_of_next op).symm.trans hs)
    simp only [NextOp.step] at forward
    rw [forward] at kept
    exact .of_state kept
  | callDone hs he hr tail =>
    cases Option.some.inj next
    exact resumed hs op legacy stack source direct reader (.inl he) hr
  | callRan hs he childRun hr tail =>
    cases Option.some.inj next
    exact resumed hs op legacy stack source direct reader (.inr ⟨_, _, ⟨childRun⟩, he, rfl⟩) hr
  | halt | callDoneEnd | callRanEnd => cases next

end Blanc.Lift
