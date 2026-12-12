import Blanc.Chain.CodeHistoryRoute
import Blanc.Lift.SpinePred

/-! # Static calls before delegated code routing -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- With code delegation and state gas off, a static child dispatches the
recipient's code and keeps the precompile switch enabled. -/
theorem staticcall_direct {ctx : CallContext} {s : Frame.State} {child : Frame} {p : Pending}
    (legacy : ctx.block.rules.stateGas = none)
    (direct : ctx.block.rules.delegationEnabled = false)
    (spawn : MessageOp.step ctx s .staticcall = .spawn child p) :
    child.message.codeAddress = some child.message.context.recipient ∧
    child.message.disablePrecompiles = false ∧ child.message.context.block = ctx.block := by
  obtain ⟨gas, target, ii, size, oi, os, rest, args⟩ := staticcall_spawn_stack legacy spawn
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at args
  subst operands
  simp only [MessageOp.step, legacy, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine, ForkRules.accessDelegation,
    direct, Bool.false_eq_true, ite_false] at spawn
  split at spawn
  · cases spawn
  simp only [prepareCall.step] at spawn
  split at spawn
  · simp only [bind, Except.bind] at spawn
    split at spawn <;> cases spawn
  · cases spawn
    exact ⟨rfl, rfl, rfl⟩

theorem staticcall_precompile {F : Frame.Run.Node} {c : Frame.Run.Call}
    (record : c ∈ Frame.Run.calls F.run)
    (op : c.site.node.start.getOp = some (.next (.message .staticcall)))
    (legacy : c.site.node.start.context.block.rules.stateGas = none)
    (direct : c.site.node.start.context.block.rules.delegationEnabled = false)
    (native : c.site.node.start.context.block.rules.isPrecompile c.child.message.context.recipient) :
    c.child.message.codeAddress = some c.child.message.context.recipient ∧
    enter c.child = .done c.result ∧
    (!c.child.message.disablePrecompiles &&
      c.child.message.context.block.rules.isPrecompile c.child.message.context.recipient) = true := by
  obtain ⟨p, pc, step⟩ := Frame.Run.calls_step_spawn record
  obtain ⟨_, eq, spawn⟩ := spawn_opcode step
  rw [op] at eq
  cases eq
  obtain ⟨code, enabled, block⟩ := staticcall_direct legacy direct spawn
  have dispatch : (!c.child.message.disablePrecompiles &&
      c.child.message.context.block.rules.isPrecompile c.child.message.context.recipient) = true := by
    rw [enabled, block, decide_eq_true native]
    rfl
  refine ⟨code, ?_, dispatch⟩
  have valid := (Frame.Run.calls_valid record).2
  cases ran : c.ran with
  | none => rwa [ran] at valid
  | some n =>
    rw [ran] at valid
    have entered := valid.1
    simp only [enter, enterWith, code, dispatch, ite_true] at entered
    split at entered <;> cases entered

end Blanc.Lift
