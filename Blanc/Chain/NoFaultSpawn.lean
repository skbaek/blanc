import Blanc.Chain.EtherMoves

/-! # A spawned child's value transfer is funded

`Message.transfer` faults (`.internal (.assertion .none)`) when the caller cannot pay the value.
A frame that `step` spawns never reaches that branch on a fork without state gas: `CALL` and
`CALLCODE` check the sender's balance before `prepareCall.step`, `DELEGATECALL` moves no value,
`STATICCALL` moves zero, and `CREATE`/`CREATE2` check the creator's balance in
`prepareCreate.step`, before a nonce increment that keeps every balance. The entered world of a
creation (`createSetUp`) keeps every balance as well (`enteredWorld_balance`). -/

namespace Blanc.Chain

open Jaune

/-- The caller can pay the value the frame moves, in its checkpoint. -/
def FundCond (f : Frame) : Prop :=
  f.message.transfersValue = true → f.message.context.value ≠ 0 →
    ¬ balOf f.checkpoint.world f.message.context.caller < f.message.context.value

/-- A funded frame's entry transfer succeeds. -/
theorem transfer_ok_of_fundCond {f : Frame} (h : FundCond f) :
    ∃ w, f.message.transfer f.enteredWorld = .ok w := by
  unfold Message.transfer
  by_cases hm : f.message.transfersValue = true ∧ f.message.context.value ≠ 0
  · rw [ite_eq_left hm]
    have hb : ¬ f.enteredWorld.state.balance f.message.context.caller < f.message.context.value := by
      change ¬ balOf f.enteredWorld f.message.context.caller < f.message.context.value
      rw [enteredWorld_balance]
      exact h hm.1 hm.2
    have hs : ∃ w, f.enteredWorld.subtractBalance f.message.context.caller f.message.context.value =
        some w := by
      unfold World.subtractBalance State.subtractBalance
      rw [ite_eq_right hb]
      exact ⟨_, rfl⟩
    obtain ⟨w, hw⟩ := hs
    rw [hw]
    exact ⟨_, rfl⟩
  · rw [ite_eq_right hm]
    exact ⟨_, rfl⟩

/-! ### Walking a message operation -/

/-- What a spawn of a message operation satisfies. -/
def FundPost : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => FundCond f

/-- Every successful value of `y` satisfies `Q`. -/
def OkP {ε β : Type} (Q : β → Prop) (y : Except ε β) : Prop := ∀ b, y = .ok b → Q b

theorem okP_bind {ε α β : Type} {Q : β → Prop} {x : Except ε α} {k : α → Except ε β}
    (h : ∀ a, OkP Q (k a)) : OkP Q (x >>= k) := by
  intro b hb
  cases x with
  | error e => cases hb
  | ok a => exact h a b hb

theorem okP_pure {ε β : Type} {Q : β → Prop} {b : β} (h : Q b) : OkP (ε := ε) Q (pure b) := by
  intro b' hb
  cases hb
  exact h

theorem okP_error {ε β : Type} {Q : β → Prop} (e : ε) : OkP Q (Except.error e : Except ε β) := by
  intro b hb
  cases hb

theorem fundPost_ofExcept {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : OkP FundPost x) : FundPost (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error e => trivial
  | ok o => exact h o rfl

/-- The call-family tail: its spawn moves the value from `caller`, whose balance in the state it
receives the guard covers. -/
theorem fundPost_prepareCall {ctx : CallContext} {s : Frame.State} {gas : Nat} {value : U256}
    {caller target codeAddress : Address} {transfer static : Bool} {ii il oi ol : Nat}
    {code : ByteArray} {disabled : Bool}
    (h : transfer = true → value ≠ 0 → ¬ (s.account caller).balance < value) :
    FundPost (prepareCall.step ctx s gas value caller target codeAddress transfer static ii il oi ol
      code disabled) := by
  unfold prepareCall.step
  split
  · exact fundPost_ofExcept (okP_bind fun _ => okP_pure trivial)
  · exact h

/-- The legacy creation tail checks the creator's balance before its nonce increment. -/
theorem fundPost_prepareCreate {ctx : CallContext} {s : Frame.State} {value : U256}
    {a : Address} {i len : Nat} : FundPost (prepareCreate.step ctx s value a i len) := by
  unfold prepareCreate.step
  apply fundPost_ofExcept
  dsimp only
  refine okP_bind fun _ => ?_
  refine okP_bind fun _ => ?_
  split
  · exact okP_bind fun _ => okP_pure trivial
  · rename_i hlt
    split
    · exact okP_bind fun _ => okP_pure trivial
    · refine okP_pure ?_
      intro _ _ hb
      change ((Jaune.State.incrementNonce _ ctx.recipient).get ctx.recipient).balance < value at hb
      rw [State.incrementNonce_get_balance] at hb
      exact hlt (.inl hb)

/-- Every spawn of a message operation, on a fork without state gas, is funded. -/
theorem fundPost_messageOp (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp)
    (hn : ctx.block.rules.stateGas = none) : FundPost (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step, hn]
  all_goals try split
  all_goals apply fundPost_ofExcept
  all_goals repeat' first
    | exact okP_error _
    | exact okP_pure trivial
    | exact okP_pure fundPost_prepareCreate
    | exact okP_pure (fundPost_prepareCall fun _ _ => ‹_›)
    | exact okP_pure (fundPost_prepareCall fun h _ => absurd h (by decide))
    | exact okP_pure (fundPost_prepareCall fun _ h => absurd rfl h)
    | refine okP_bind fun _ => ?_
    | split

/-- **A spawned child is funded.** On a fork without state gas, the value transfer of a child
that `step` spawns succeeds at its entry. -/
theorem step_spawn_transfer_ok {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hn : r.context.block.rules.stateGas = none) (h : step r = .ok (.spawn child p pc)) :
    ∃ w, child.message.transfer child.enteredWorld = .ok w := by
  obtain ⟨x, hx⟩ := step_spawn_message h
  have hp := fundPost_messageOp r.context r.state x hn
  rw [hx] at hp
  exact transfer_ok_of_fundCond hp

end Blanc.Chain
