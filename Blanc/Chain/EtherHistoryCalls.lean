import Blanc.Chain.EtherHistoryEntry
import Blanc.Chain.CodeHistoryRoute

/-! Native payer and recipient fields, and exact accounting of a message's value. -/

namespace Blanc.Chain

open Jaune

/-- The value cost of the message transfer. A delegated inherited value is excluded. -/
def messageEther (m : Message) : Nat :=
  if m.transfersValue then m.context.value.toNat else 0

/-- A successful transfer admits the exact debit and credit at every address. Self-transfers
have both terms at the same address. -/
theorem transfer_balance_ledger {m : Message} {w w' : World} {a : Address}
    (h : m.transfer w = .ok w') (hB : totalEther w.state < 2 ^ 256) :
    bal w.state a + (if m.context.recipient = a then messageEther m else 0) =
      bal w'.state a + (if m.context.caller = a then messageEther m else 0) := by
  by_cases hm : m.transfersValue = true ∧ m.context.value ≠ 0
  · have hether : messageEther m = m.context.value.toNat := by rw [messageEther, ite_eq_left hm.1]
    rw [hether]
    by_cases hs : m.context.caller = m.context.recipient
    · have hb := congrArg U256.toNat ((transfer_balance h a).2.1 hs)
      change bal w'.state a = bal w.state a at hb
      rw [hb, hs]
    · by_cases hr : m.context.recipient = a
      · subst a
        rw [ite_eq_left rfl, ite_eq_right hs, Nat.add_zero, transfer_credit_exact h hB hm hs]
      · by_cases hc : m.context.caller = a
        · subst a
          have hword := (transfer_balance h m.context.caller).2.2.2 hs rfl
          rw [ite_eq_left hm.1] at hword
          have hle : m.context.value ≤ w.state.balance m.context.caller := by
            unfold Message.transfer at h
            rw [ite_eq_left hm] at h
            split at h
            · cases h
            · rename_i moved hmove
              unfold World.subtractBalance at hmove
              cases hsub : w.state.subtractBalance m.context.caller m.context.value with
              | none => rw [hsub] at hmove; cases hmove
              | some s => exact (State.of_subtractBalance hsub).1
          have hbal := congrArg U256.toNat hword
          change bal w'.state m.context.caller = (w.state.balance m.context.caller - m.context.value).toNat at hbal
          rw [U256.toNat_sub_eq_of_le _ _ hle] at hbal
          rw [ite_eq_right hr, ite_eq_left rfl, Nat.add_zero, hbal]
          exact (Nat.sub_add_cancel (U256.toNat_le_toNat hle)).symm
        · have hb := congrArg U256.toNat ((transfer_balance h a).1 (Ne.symm hc) (Ne.symm hr))
          change bal w'.state a = bal w.state a at hb
          rw [ite_eq_right hr, ite_eq_right hc, hb]
  · have hzero : messageEther m = 0 := by
      unfold messageEther
      split
      · rename_i ht
        have hv : m.context.value = 0 := Classical.byContradiction fun hv => hm ⟨ht, hv⟩
        rw [hv]
        rfl
      · rfl
    unfold Message.transfer at h
    rw [ite_eq_right hm] at h
    cases h
    simp only [hzero, ite_self]

/-- The debit comes from the executing account. An unpaid nonzero value arises only by
delegating in the same storage context. -/
def SpawnEtherRoute (ctx : CallContext) (op : Jaune.MessageOp) (f : Frame) : Prop :=
  (f.message.transfersValue = true → f.message.context.caller = ctx.recipient) ∧
  (f.message.transfersValue = false → f.message.context.value = 0 ∨
    op = .delegatecall ∧ f.message.context.recipient = ctx.recipient)

private def OutcomeEtherRoute (ctx : CallContext) (op : Jaune.MessageOp) : MessageOp.Outcome → Prop
  | .done _ => True
  | .spawn f _ => SpawnEtherRoute ctx op f

private theorem route_outcome {ctx : CallContext} {op : Jaune.MessageOp}
    {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome}
    (h : Walk (fun _ => True) (OutcomeEtherRoute ctx op) x) :
    OutcomeEtherRoute ctx op (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error => trivial
  | ok o => exact h

private theorem prepareCall_route {ctx : CallContext} {op : Jaune.MessageOp} {s : Frame.State}
    {gas : Nat} {v : U256} {caller target addr : Address} {t stat : Bool}
    {i l j n : Nat} {code : ByteArray} {disabled : Bool}
    (hc : t = true → caller = ctx.recipient)
    (ht : t = false → v = 0 ∨ op = .delegatecall ∧ target = ctx.recipient) :
    OutcomeEtherRoute ctx op (prepareCall.step ctx s gas v caller target addr t stat i l j n code disabled) := by
  unfold prepareCall.step
  split
  · apply route_outcome
    exact walkAny' fun _ => trivial
  · exact ⟨hc, ht⟩

private theorem prepareCreate_route {ctx : CallContext} {op : Jaune.MessageOp} {s : Frame.State}
    {v : U256} {target : Address} {i n : Nat} :
    OutcomeEtherRoute ctx op (prepareCreate.step ctx s v target i n) := by
  unfold prepareCreate.step
  apply route_outcome
  simp only [bind, Except.bind, pure, Except.pure, Except.assert, Frame.State.assertDynamic]
  repeat' split
  all_goals first
    | trivial
    | exact ⟨fun _ => rfl, fun h => nomatch h⟩

local macro "ether_route_walk" : tactic => `(tactic| repeat' first
  | (with_reducible apply walkAny'; intro x; try (guard_hyp x : _ × _; rcases x with ⟨_, _⟩); try dsimp only)
  | (apply prepareCall_route <;> (solve
      | intro h; cases h
      | intro _; rfl
      | intro _; exact Or.inr ⟨rfl, rfl⟩))
  | exact prepareCreate_route
  | simp only [pure, Except.pure, Walk.ok_iff, Walk.error_iff]
  | simp only [bind_ok'']
  | split
  | exact True.intro)

private theorem messageOp_route (ctx : CallContext) (s : Frame.State) (op : Jaune.MessageOp)
    (hn : ctx.block.rules.stateGas = none) :
    OutcomeEtherRoute ctx op (MessageOp.step ctx s op) := by
  cases op <;> simp only [MessageOp.step, hn]
  all_goals first
    | (apply route_outcome; ether_route_walk)
    | (split; apply route_outcome; ether_route_walk)

/-- The actual spawn has native payer and inherited-value semantics under the covered rules. -/
theorem step_spawn_etherRoute {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn f p pc)) (hn : r.context.block.rules.stateGas = none) :
    ∃ op, r.getOp = some (.next (.message op)) ∧ SpawnEtherRoute r.context op f := by
  obtain ⟨op, hop, hspawn⟩ := spawn_opcode hs
  have hr := messageOp_route r.context r.state op hn
  rw [hspawn] at hr
  exact ⟨op, hop, hr⟩

end Blanc.Chain
