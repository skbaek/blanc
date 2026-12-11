import Blanc.Chain.SpineBridgeFacts
import Jaune.FrameRun.Warmth

/-!
# A frame's own account and its sender are warm where it starts (EIP-2929)

A call warms the account it calls before it spawns the child (`MessageOp.step_spawn_recipient`),
a code call (`CALLCODE`, `DELEGATECALL`) runs as its caller's own account, and a creation warms
the account it creates; every frame's sender is its caller's own account or its caller's sender
(`MessageOp.step_spawn_caller`). So a frame whose own account and sender are warm where it starts
(`SelfWarm`) spawns only children that are `SelfWarm` too (`selfWarm_child`), on forks with
EIP-2929 warming and no state gas: every frame reached from a transaction's own frame, which starts
with its sender and its recipient warm, starts with its own account and its sender warm.
-/

namespace Blanc.Chain

open Jaune

private theorem ofExcept_bind_spawn {α : Type} {x : Except (ExceptionalHalt × Frame.State) α}
    {k : α → Except (ExceptionalHalt × Frame.State) MessageOp.Outcome} {child : Frame} {p : Pending}
    (h : MessageOp.Outcome.ofExcept (x >>= k) = .spawn child p) :
    ∃ v, x = .ok v ∧ MessageOp.Outcome.ofExcept (k v) = .spawn child p := by
  cases x with
  | error e => cases h
  | ok v => exact ⟨v, rfl, h⟩

private theorem liftMachineValue_substate {α : Type}
    {core : Machine → Except (ExceptionalHalt × Machine) (α × Machine)} {s s' : Frame.State} {a : α}
    (h : s.liftMachineValue core = .ok (a, s')) : s'.substate = s.substate := by
  unfold Frame.State.liftMachineValue at h
  split at h
  · cases h
  · cases h; rfl

private theorem liftMachine_substate {core : Machine → Except (ExceptionalHalt × Machine) Machine}
    {s s' : Frame.State} (h : s.liftMachine core = .ok s') : s'.substate = s.substate := by
  unfold Frame.State.liftMachine at h
  split at h
  · cases h
  · cases h; rfl

private theorem accessDelegation_keeps (rules : ForkRules) (s : Frame.State) {a x : Address}
    (ha : a ∈ s.accessedAddresses) :
    a ∈ (ForkRules.accessDelegation rules s x).2.2.2.2.accessedAddresses := by
  unfold ForkRules.accessDelegation
  split
  · unfold GasSchedule.accessDelegation
    dsimp only
    split
    · exact Std.HashSet.mem_insert.2 (.inr ha)
    · exact ha
  · exact ha

/-- **A spawned child's sender is its caller's own account or its caller's sender**, for every
call and creation, on every fork. -/
theorem MessageOp.step_spawn_caller {ctx : CallContext} {s : Frame.State} {x : MessageOp} {child : Frame} {p : Pending}
    (h : MessageOp.step ctx s x = .spawn child p) :
    child.message.context.caller = ctx.recipient ∨ child.message.context.caller = ctx.caller := by
  cases x <;> simp only [MessageOp.step, prepareCall.step, prepareCallAmsterdam.step, prepareCreate.step,
    prepareCreateAmsterdam.step, bind, Except.bind, pure, Except.pure, Except.assert,
    Frame.State.assertDynamic] at h
  all_goals repeat' split at h
  all_goals simp only [MessageOp.Outcome.ofExcept, MessageOp.Outcome.spawn.injEq, reduceCtorEq] at h
  all_goals (obtain ⟨rfl, rfl⟩ := h; first | exact .inl rfl | exact .inr rfl)

private theorem prepareCall_spawn {ctx : CallContext} {s : Frame.State} {gas : Nat} {value : U256}
    {caller target codeAddress : Address} {transfer static : Bool} {ii il oi ol : Nat}
    {code : ByteArray} {disabled : Bool} {child : Frame} {p : Pending}
    (h : prepareCall.step ctx s gas value caller target codeAddress transfer static ii il oi ol code
      disabled = .spawn child p) :
    child.message.context.recipient = target ∧ child.checkpoint = s.withReturnData [] := by
  unfold prepareCall.step at h
  split at h
  · simp only [bind, Except.bind, pure, Except.pure] at h
    split at h <;> simp only [MessageOp.Outcome.ofExcept, reduceCtorEq] at h
  · cases h
    exact ⟨rfl, rfl⟩

/-- **A spawned call's recipient is warm in the child's checkpoint, or it is the caller's own
account** (EIP-2929, no state gas): `CALL` and `STATICCALL` warm the account they call, `CALLCODE`
and `DELEGATECALL` run as the caller's own account, and a creation warms the account it creates. -/
theorem MessageOp.step_spawn_recipient {ctx : CallContext} {s : Frame.State} {x : MessageOp}
    {child : Frame} {p : Pending} (h : MessageOp.step ctx s x = .spawn child p)
    (hgas : ctx.block.rules.stateGas = none) (hacc : ctx.block.rules.access = .eip2929) :
    child.message.context.recipient ∈ child.checkpoint.accessedAddresses ∨
      child.message.context.recipient = ctx.recipient := by
  have created : child.message.kind = .create →
      child.message.context.recipient ∈ child.checkpoint.accessedAddresses := fun hk => by
    rcases MessageOp.step_spawn_cases h with ⟨hk', _⟩ | ⟨_, _, hw⟩
    · rw [hk] at hk'; cases hk'
    · exact hw
  cases x with
  | create | create2 =>
    left
    apply created
    simp only [MessageOp.step, hgas, prepareCreate.step, bind, Except.bind, pure, Except.pure,
      Except.assert, Frame.State.assertDynamic] at h
    repeat' split at h
    all_goals simp only [MessageOp.Outcome.ofExcept, MessageOp.Outcome.spawn.injEq, reduceCtorEq] at h
    all_goals (obtain ⟨rfl, rfl⟩ := h; rfl)
  | call =>
    left
    simp only [MessageOp.step, hgas, hacc] at h
    obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨⟨callee, _⟩, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨⟨_, s7⟩, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨s8, h8, h⟩ := ofExcept_bind_spawn h
    obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
    dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
      cases h
    · obtain ⟨recipient, checkpoint⟩ := prepareCall_spawn h
      rw [recipient, checkpoint]
      unfold Frame.State.chargeGas at h8
      change callee ∈ s8.substate.accessedAddresses
      rw [liftMachine_substate h8]
      exact accessDelegation_keeps _ _ Std.HashSet.mem_insert_self
  | staticcall =>
    left
    simp only [MessageOp.step, hgas, hacc] at h
    obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨⟨callee, _⟩, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨_, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨⟨_, s6⟩, _, h⟩ := ofExcept_bind_spawn h
    obtain ⟨s8, h8, h⟩ := ofExcept_bind_spawn h
    obtain ⟨recipient, checkpoint⟩ := prepareCall_spawn h
    rw [recipient, checkpoint]
    unfold Frame.State.chargeGas at h8
    change callee ∈ s8.substate.accessedAddresses
    rw [liftMachine_substate h8]
    exact accessDelegation_keeps _ _ Std.HashSet.mem_insert_self
  | callcode | delegatecall =>
    right
    simp only [MessageOp.step, hgas, prepareCall.step, bind, Except.bind, pure, Except.pure] at h
    repeat' split at h
    all_goals simp only [MessageOp.Outcome.ofExcept, MessageOp.Outcome.spawn.injEq, reduceCtorEq] at h
    all_goals (obtain ⟨rfl, rfl⟩ := h; rfl)

/-- Every address warm where a frame starts is warm at each node of its spine. -/
theorem spine_warm {F n : Frame.Run.Node} (hn : n ∈ Frame.Run.spine F.run) {a : Address}
    (ha : a ∈ F.start.state.accessedAddresses) : a ∈ n.start.state.accessedAddresses := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
  have hd : i < (spinePos F.run).length := by
    rw [spinePos_length]
    exact (List.getElem?_eq_some_iff.mp hi).1
  have hv := (spine_events F.run [] true true [] 0 i n _ hi (List.getElem?_eq_getElem hd)).1
  exact Frame.Run.visits_warm F.run ha
    (List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hv, rfl⟩)

/-- **A frame's own account and its sender are warm where it starts**, on a fork with EIP-2929
warming and no state gas. -/
def SelfWarm (n : Frame.Run.Node) : Prop :=
  n.start.context.recipient ∈ n.start.state.accessedAddresses ∧
    n.start.context.caller ∈ n.start.state.accessedAddresses ∧
    n.start.context.block.rules.stateGas = none ∧ n.start.context.block.rules.access = .eip2929

/-- **Every child a `SelfWarm` frame enters is `SelfWarm`**, in the shape `callsTried_reached`
asks of a property every entered child inherits. -/
theorem selfWarm_child {F w : Frame.Run.Node} {f : Frame} {p : Pending} {pc : Nat}
    {cr : Frame.Running} {out : Except Fault Frame.Exit} (run : Frame.Run cr (.exit out))
    (hF : SelfWarm F) (hw : w ∈ Frame.Run.spine F.run) (hs : step w.start = .ok (.spawn f p pc))
    (he : enter f = .run cr) : SelfWarm ⟨cr, out, run⟩ := by
  obtain ⟨hrec, hcal, hgas, hacc⟩ := hF
  have same : w.start.context = F.start.context := by
    rcases F with ⟨r, o, t⟩
    exact spine_context t w hw
  have keep : ∀ a, a ∈ F.start.state.accessedAddresses → a ∈ cr.state.accessedAddresses :=
    fun a ha => step_spawn_child_warm hs he (spine_warm hw ha)
  obtain ⟨x, hx⟩ := step_spawn_message hs
  have ctxEq := Frame.enter_run_context he
  have block := (MessageOp.step_spawn_context hx).1
  rw [same] at hx block
  have hacc' : cr.context.block.rules.access = .eip2929 := by rw [ctxEq, block]; exact hacc
  have hgas' : cr.context.block.rules.stateGas = none := by rw [ctxEq, block]; exact hgas
  refine ⟨?_, ?_, hgas', hacc'⟩
  · change cr.context.recipient ∈ cr.state.accessedAddresses
    rw [ctxEq]
    rcases MessageOp.step_spawn_recipient hx hgas hacc with warm | own
    · rw [Frame.enter_run_accessedAddresses he]
      exact warm
    · rw [own]
      exact keep _ hrec
  · change cr.context.caller ∈ cr.state.accessedAddresses
    rw [ctxEq]
    rcases MessageOp.step_spawn_caller hx with own | sender
    · rw [own]
      exact keep _ hrec
    · rw [sender]
      exact keep _ hcal

end Blanc.Chain
