import Blanc.Chain.CodeHistoryRoute
import Blanc.Lift.SpinePred

/-! # Static calls before delegated code routing -/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- Code of any length but a designator's 23 bytes designates no delegate. The
empty code of a precompile's account is one case. -/
theorem getDelegatedCodeAddress_of_size {code : ByteArray} (size : code.size ≠ eoaDelegatedCodeLength) :
    getDelegatedCodeAddress code = none :=
  ite_eq_right fun designated => size designated.1

/-- Code that does not begin with `0xef0100` designates no delegate. -/
theorem getDelegatedCodeAddress_of_prefix {code : ByteArray}
    (start : code.sliceD 0 3 (0 : UInt8) ≠ eoaDelegationMarker) : getDelegatedCodeAddress code = none :=
  ite_eq_right fun designated => start designated.2

/-- Code that is no designator has no delegate under any fork's rules. -/
theorem delegatedCodeAddress_of_none (rules : ForkRules) {code : ByteArray}
    (direct : getDelegatedCodeAddress code = none) : rules.delegatedCodeAddress code = none := by
  unfold ForkRules.delegatedCodeAddress
  split
  · exact direct
  · rfl

/-- Code access at a target the fork's rules give no delegate. -/
theorem accessDelegation_direct {rules : ForkRules} {s : Frame.State} {a : Address}
    (direct : rules.delegatedCodeAddress (s.code a) = none) :
    rules.accessDelegation s a = ⟨false, a, s.code a, 0, s⟩ := by
  unfold ForkRules.accessDelegation
  unfold ForkRules.delegatedCodeAddress at direct
  split at direct
  · rw [ite_eq_left ‹_›]
    simp only [GasSchedule.accessDelegation, direct]
  · rw [ite_eq_right ‹_›]

/-- With state gas off, a static child of a target without a delegate runs the
target's own code at the target's address and keeps the precompile switch on.
Delegation may be enabled: only the target's code matters. -/
theorem staticcall_direct {ctx : CallContext} {s : Frame.State} {child : Frame} {p : Pending}
    (legacy : ctx.block.rules.stateGas = none)
    (direct : ctx.block.rules.delegatedCodeAddress (s.code child.message.context.recipient) = none)
    (spawn : MessageOp.step ctx s .staticcall = .spawn child p) :
    child.message.codeAddress = some child.message.context.recipient ∧
    child.message.context.code = s.code child.message.context.recipient ∧
    child.message.disablePrecompiles = false ∧ child.message.context.block = ctx.block := by
  obtain ⟨gas, target, ii, size, oi, os, rest, args⟩ := staticcall_spawn_stack legacy spawn
  rw [(message_step_spawn_eq_of_staticcall args legacy spawn).2.2.2.1] at direct
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at args
  subst operands
  simp only [MessageOp.step, legacy, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine] at spawn
  rw [accessDelegation_direct (by cases ctx.block.rules.access <;> exact direct)] at spawn
  split at spawn
  · cases spawn
  simp only [prepareCall.step] at spawn
  split at spawn
  · simp only [bind, Except.bind] at spawn
    split at spawn <;> cases spawn
  · cases spawn
    refine ⟨rfl, ?_, rfl, rfl⟩
    simp only [callMessage]
    cases ctx.block.rules.access <;> rfl

/-- A recorded static call to a precompile whose account holds no designator ran
the precompile at entry. Delegation may be enabled. -/
theorem staticcall_precompile_of_direct {F : Frame.Run.Node} {c : Frame.Run.Call}
    (record : c ∈ Frame.Run.calls F.run)
    (op : c.site.node.start.getOp = some (.next (.message .staticcall)))
    (legacy : c.site.node.start.context.block.rules.stateGas = none)
    (direct : c.site.node.start.context.block.rules.delegatedCodeAddress
      (c.site.node.start.state.code c.child.message.context.recipient) = none)
    (native : c.site.node.start.context.block.rules.isPrecompile c.child.message.context.recipient) :
    c.child.message.codeAddress = some c.child.message.context.recipient ∧
    enter c.child = .done c.result ∧
    (!c.child.message.disablePrecompiles &&
      c.child.message.context.block.rules.isPrecompile c.child.message.context.recipient) = true := by
  obtain ⟨p, pc, step⟩ := Frame.Run.calls_step_spawn record
  obtain ⟨_, eq, spawn⟩ := spawn_opcode step
  rw [op] at eq
  cases eq
  obtain ⟨code, _, enabled, block⟩ := staticcall_direct legacy direct spawn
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

/-- The form for forks before Prague, where no account's code can delegate. -/
theorem staticcall_precompile {F : Frame.Run.Node} {c : Frame.Run.Call}
    (record : c ∈ Frame.Run.calls F.run)
    (op : c.site.node.start.getOp = some (.next (.message .staticcall)))
    (legacy : c.site.node.start.context.block.rules.stateGas = none)
    (direct : c.site.node.start.context.block.rules.delegationEnabled = false)
    (native : c.site.node.start.context.block.rules.isPrecompile c.child.message.context.recipient) :
    c.child.message.codeAddress = some c.child.message.context.recipient ∧
    enter c.child = .done c.result ∧
    (!c.child.message.disablePrecompiles &&
      c.child.message.context.block.rules.isPrecompile c.child.message.context.recipient) = true :=
  staticcall_precompile_of_direct record op legacy (ForkRules.delegatedCodeAddress_disabled direct _)
    native

end Blanc.Lift
