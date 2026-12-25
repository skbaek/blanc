import Blanc.Chain.CodeHistoryRoute
import Jaune.GasFacts

/-!
# What a call-family instruction hands its child

Contract-neutral, on forks without state gas. `spawn_direct_code`: a child that runs the code of
the account whose storage it uses runs that account's stored code. `spawn_gas_lt`: a child that is
sent no value has less than `2 ^ 256` gas, the gas word on the caller's stack.
-/

namespace Blanc.Chain

open Jaune

/-- A call whose code address is its recipient runs the recipient's stored code, whichever
instruction made it, when that code is no delegation designator. -/
theorem spawn_direct_code {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat} {a : Address}
    {code : ByteArray} (hs : step r = .ok (.spawn f p pc))
    (hn : r.context.block.rules.stateGas = none) (kind : f.message.kind = .call)
    (codeAddress : f.message.codeAddress = some a) (recipient : f.message.context.recipient = a)
    (stored : r.state.world.state.getCode a = code) (direct : ¬ isValidDelegation code) :
    f.message.context.code = code := by
  by_cases op : r.getOp = some (.next (.message .delegatecall)) ∨
      r.getOp = some (.next (.message .callcode))
  · exact ((delegate_spawn_route hs hn op).2 a codeAddress).trans stored
  · exact spawn_call_code_at_recipient hs hn recipient kind stored direct
      (fun _ h => op (.inr h)) (fun _ h => op (.inl h))

/-- A child sent no value has a grant that is a word. -/
private def Granted : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => f.message.kind = .call → f.message.context.value = 0 → f.message.gas < 2 ^ 256

private theorem granted_ofExcept {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk (fun _ => True) Granted x) : Granted (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error => trivial
  | ok => exact h

private theorem granted_prepareCall (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfer static : Bool) (ii il oi ol : Nat)
    (code : ByteArray) (disabled : Bool) (h : value = 0 → gas < 2 ^ 256) :
    Granted (prepareCall.step ctx s gas value caller target codeAddress transfer static
      ii il oi ol code disabled) := by
  unfold prepareCall.step
  split
  · exact granted_ofExcept (walkAny' fun _ => trivial)
  · exact fun _ => h

private theorem grant_lt (gas : U256) (left memory extra : Nat) :
    (MessageCall.gasCostAndChildGas 0 gas.toNat left memory extra).2 < 2 ^ 256 :=
  Nat.lt_of_le_of_lt
    (MessageCall.gasCostAndChildGas_child_at_most_requested_of_zero_value _ _ _ _ _)
    (U256.toNat_lt gas)

private theorem grant_lt_of {value : U256} (none : value = 0) (gas : U256)
    (left memory extra : Nat) :
    (MessageCall.gasCostAndChildGas value.toNat gas.toNat left memory extra).2 < 2 ^ 256 := by
  subst none
  exact grant_lt gas left memory extra

local macro "grant_walk" : tactic => `(tactic| repeat' first
  | (refine walkAny' fun _ => ?_; try dsimp only)
  | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
  | exact True.intro
  | split)

private theorem step_granted (ctx : CallContext) (s : Frame.State) (op : MessageOp)
    (hn : ctx.block.rules.stateGas = none)
    (family : op = .call ∨ op = .callcode ∨ op = .delegatecall ∨ op = .staticcall) :
    Granted (MessageOp.step ctx s op) := by
  rcases family with rfl | rfl | rfl | rfl <;> simp only [MessageOp.step, hn] <;>
    apply granted_ofExcept <;> grant_walk
  all_goals
    apply granted_prepareCall
    intro none
    first
      | exact grant_lt_of none _ _ _ _
      | exact grant_lt _ _ _ _

/-- A call that sends no value is given less than `2 ^ 256` gas. -/
theorem spawn_gas_lt {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f p pc)) (hn : r.context.block.rules.stateGas = none)
    (kind : f.message.kind = .call) (value : f.message.context.value = 0) :
    f.message.gas < 2 ^ 256 := by
  obtain ⟨op, _, spawn⟩ := spawn_opcode hs
  have family : op = .call ∨ op = .callcode ∨ op = .delegatecall ∨ op = .staticcall := by
    cases op with
    | call => exact .inl rfl
    | callcode => exact .inr (.inl rfl)
    | delegatecall => exact .inr (.inr (.inl rfl))
    | staticcall => exact .inr (.inr (.inr rfl))
    | create =>
      have h := message_create_kind r.context r.state
      rw [spawn] at h
      cases h.symm.trans kind
    | create2 =>
      have h := message_create2_kind r.context r.state
      rw [spawn] at h
      cases h.symm.trans kind
  have h := step_granted r.context r.state op hn family
  rw [spawn] at h
  exact h kind value

end Blanc.Chain
