import Jaune.MessageCall.SpawnFacts

/-!
# A creator does not run as the account it creates (forks without state gas)

Jaune's legacy creation (`prepareCreate.step`) increments the creator's nonce before the collision
test on the new address, and only spawns when the new address has nonce zero and no code; the
creator's nonce was below `UInt64.max` (else no spawn). So a creation spawned by a frame running
as `a` is never at `a`. Under state gas (`prepareCreateAmsterdam.step`) the test comes first, and
this local argument does not apply. Contract-neutral.
-/

namespace Blanc.Lift.CreationCollision

open Jaune

theorem incrementNonce_nonce_ne_zero {w : State} {a : Address} (hn : (w.get a).nonce ≠ UInt64.max) :
    ((w.incrementNonce a).get a).nonce ≠ 0 := by
  have hne : (w.get a).nonce + 1 ≠ 0 := by
    intro h
    apply hn
    have := congrArg UInt64.toNat h
    rw [UInt64.toNat_add] at this
    have hlt := UInt64.toNat_lt_size (w.get a).nonce
    apply UInt64.toNat_inj.mp
    simp only [UInt64.toNat_one, UInt64.toNat_zero, UInt64.size] at this hlt ⊢
    rw [show UInt64.max.toNat = 18446744073709551615 from rfl]
    omega
  unfold State.incrementNonce State.writeAccount
  dsimp only
  have hnot : ¬ ({ w.get a with nonce := (w.get a).nonce + 1 } : Account).isEmpty := by
    intro h
    exact hne h.2.1
  split
  · rename_i hc
    exact absurd (of_decide_eq_true hc) hnot
  · simp only [State.get]
    rw [Std.TreeMap.getD_insert_self]
    exact hne

theorem prepareCreate_not_self {ctx : CallContext} {s : Frame.State} {v : U256} {a : Address}
    {i n : Nat} {f : Frame} {p : Pending} (h : prepareCreate.step ctx s v a i n = .spawn f p) :
    ctx.recipient ≠ a := by
  intro hra
  subst hra
  simp only [prepareCreate.step, bind, Except.bind, pure, Except.pure, Except.assert,
    Frame.State.assertDynamic] at h
  repeat' split at h
  all_goals simp only [MessageOp.Outcome.ofExcept, MessageOp.Outcome.spawn.injEq, reduceCtorEq] at h
  rename_i h1 h2
  exact h2 (Or.inl (incrementNonce_nonce_ne_zero fun hm => h1 (Or.inr (Or.inl hm))))

theorem prepareCreate_not_child {ctx : CallContext} {s : Frame.State} {v : U256} {a : Address}
    {i n : Nat} {f : Frame} {p : Pending} (h : prepareCreate.step ctx s v a i n = .spawn f p) :
    ctx.recipient ≠ f.message.context.recipient := by
  rw [(prepareCreate.step_spawn_checkpoint h).2.2.2.2.1]
  exact prepareCreate_not_self h

theorem ofExcept_eq_spawn {x : Except (ExceptionalHalt × Frame.State) MessageOp.Outcome} {f : Frame}
    {p : Pending} (h : MessageOp.Outcome.ofExcept x = .spawn f p) : x = .ok (.spawn f p) := by
  cases x with
  | error e => cases e; cases h
  | ok o => exact congrArg Except.ok h

theorem bind_ok {ε α β : Type} {y : Except ε α} {k : α → Except ε β} {o : β}
    (h : y >>= k = .ok o) : ∃ a, k a = .ok o := by
  cases y with
  | error e => cases h
  | ok a => exact ⟨a, h⟩

theorem messageOp_create_not_self {ctx : CallContext} {s : Frame.State} {x : MessageOp} {f : Frame}
    {p : Pending} (h : MessageOp.step ctx s x = .spawn f p) (hk : f.message.kind = .create)
    (hsg : ctx.block.rules.stateGas = none) : ctx.recipient ≠ f.message.context.recipient := by
  have hcall : ∀ {ctx' s' gas value caller target codeAddress transfer static ii il oi ol code
      disabled}, prepareCall.step ctx' s' gas value caller target codeAddress transfer static ii il oi ol
        code disabled = .spawn f p → False := fun hc =>
    absurd ((prepareCall.step_spawn_kind hc).1.symm.trans hk) (by intro e; cases e)
  cases x <;> simp only [MessageOp.step, hsg] at h
  case create2 =>
    split at h
    · have hx := ofExcept_eq_spawn h
      repeat (obtain ⟨_, hx⟩ := bind_ok hx)
      exact prepareCreate_not_child (Except.ok.inj hx)
    · cases ofExcept_eq_spawn h
  case create =>
    have hx := ofExcept_eq_spawn h
    repeat (obtain ⟨_, hx⟩ := bind_ok hx)
    exact prepareCreate_not_child (Except.ok.inj hx)
  all_goals
    have hx := ofExcept_eq_spawn h
    repeat (obtain ⟨_, hx⟩ := bind_ok hx)
    first
      | exact (hcall (Except.ok.inj hx)).elim
      | (split at hx
         · repeat (obtain ⟨_, hx⟩ := bind_ok hx)
           cases hx
         · exact (hcall (Except.ok.inj hx)).elim)

/-- **A spawned creation is never at its creator's address**, on rules without state gas. -/
theorem step_create_not_self {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (h : step r = .ok (.spawn f p pc)) (hk : f.message.kind = .create)
    (hsg : r.context.block.rules.stateGas = none) : r.context.recipient ≠ f.message.context.recipient :=
  let ⟨_, hx⟩ := step_spawn_message h
  messageOp_create_not_self hx hk hsg

end Blanc.Lift.CreationCollision
