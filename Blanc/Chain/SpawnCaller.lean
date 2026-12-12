import Blanc.Chain.CodeHistoryRoute
import Blanc.Chain.StaticSubtree
import Blanc.Chain.FrameFacts

/-! Caller and recipient of a spawned frame without state gas. -/

namespace Blanc.Chain

open Jaune

/-- **Who sends a spawned child**: the spawning frame's own account, or, for a `DELEGATECALL`,
the spawning frame's sender, into the spawning frame's own account. -/
def SpawnCallerRoute (ctx : CallContext) (op : Jaune.MessageOp) (f : Frame) : Prop :=
  f.message.context.caller = ctx.recipient ∨
    (op = .delegatecall ∧ f.message.context.caller = ctx.caller ∧
      f.message.context.recipient = ctx.recipient)

private def OutcomeCallerRoute (ctx : CallContext) (op : Jaune.MessageOp) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => SpawnCallerRoute ctx op f ∧ (op = .call → f.message.transfersValue = true)

private theorem callerRoute_outcome {ctx : CallContext} {op : Jaune.MessageOp}
    {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk (fun _ => True) (OutcomeCallerRoute ctx op) x) :
    OutcomeCallerRoute ctx op (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error => trivial
  | ok o => exact h

private theorem prepareCall_callerRoute {ctx : CallContext} {op : Jaune.MessageOp} {s : Frame.State}
    {gas : Nat} {v : U256} {caller target addr : Address} {t stat : Bool}
    {i l j n : Nat} {code : ByteArray} {disabled : Bool}
    (hc : caller = ctx.recipient ∨ (op = .delegatecall ∧ caller = ctx.caller ∧ target = ctx.recipient))
    (ht : op = .call → t = true) :
    OutcomeCallerRoute ctx op
      (prepareCall.step ctx s gas v caller target addr t stat i l j n code disabled) := by
  unfold prepareCall.step
  split
  · apply callerRoute_outcome
    exact walkAny' fun _ => trivial
  · exact ⟨hc, ht⟩

private theorem prepareCreate_callerRoute {ctx : CallContext} {op : Jaune.MessageOp} {s : Frame.State}
    {v : U256} {target : Address} {i n : Nat} (other : op ≠ .call) :
    OutcomeCallerRoute ctx op (prepareCreate.step ctx s v target i n) := by
  unfold prepareCreate.step
  apply callerRoute_outcome
  simp only [bind, Except.bind, pure, Except.pure, Except.assert, Frame.State.assertDynamic]
  repeat' split
  all_goals first
    | trivial
    | exact ⟨Or.inl rfl, fun eq => (other eq).elim⟩

local macro "caller_route_walk" : tactic => `(tactic| repeat' first
  | (with_reducible apply walkAny'; intro x; try (guard_hyp x : _ × _; rcases x with ⟨_, _⟩); try dsimp only)
  | (apply prepareCall_callerRoute <;> first
      | exact Or.inl rfl
      | exact Or.inr ⟨rfl, rfl, rfl⟩
      | decide)
  | exact prepareCreate_callerRoute (by decide)
  | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
  | simp only [bind_ok'']
  | split
  | exact True.intro)

private theorem messageOp_callerRoute (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp)
    (hn : ctx.block.rules.stateGas = none) :
    OutcomeCallerRoute ctx op (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step, hn]
  all_goals first
    | (apply callerRoute_outcome; caller_route_walk)
    | (split; apply callerRoute_outcome; caller_route_walk)

/-- **A spawned child's sender** is the spawning frame's account, or, at a `DELEGATECALL`, the
spawning frame's own sender, with the spawning frame's account as recipient. -/
theorem step_spawn_callerRoute {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f p pc)) (hn : r.context.block.rules.stateGas = none) :
    ∃ op, r.getOp = some (.next (.message op)) ∧ SpawnCallerRoute r.context op f := by
  obtain ⟨op, hop, hspawn⟩ := spawn_opcode hs
  have hr := messageOp_callerRoute r.context r.state op hn
  rw [hspawn] at hr
  exact ⟨op, hop, hr.1⟩

/-- CALL sets the transfer flag even when the amount is zero. -/
theorem call_spawn_transfersValue {ctx : CallContext} {s : Frame.State} {f : Frame} {p : Pending}
    (hn : ctx.block.rules.stateGas = none) (spawn : MessageOp.step ctx s .call = .spawn f p) :
    f.message.transfersValue = true := by
  have hr := messageOp_callerRoute ctx s .call hn
  rw [spawn] at hr
  exact hr.2 rfl

end Blanc.Chain
