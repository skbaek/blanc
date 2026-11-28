import Blanc.Chain.FrameFacts

/-!
# A step keeps every account's nonempty code

Contract-neutral (goal `blanc-uniswap-line-v1`, unit hist-d5). In Jaune a frame step writes an
account's code nowhere: the world writes a step can make are storage and transient words, the
recipient's nonce increment, balance writes and an account's presence (`Closed`), and
`SELFDESTRUCT` only moves balance and schedules the deletion in the substate (the deletion happens
at a transaction's settlement, `settleSelfDestructs`). An account whose code is nonempty is never
empty, so no balance write erases it. So:

* `step_code`: every outcome of a step of **any** frame (its own recipient included) keeps the code
  of an account whose code is nonempty (the next state, an exit's state, a spawned child's
  checkpoint);
* `enter_code`: entering a child keeps it from the checkpoint to the entered frame, and to the
  world of a child that finished at entry, given J11 (`create_fresh`: a creation's checkpoint has
  no code at the new address, so no creation enters at an account holding code);
* `State.get_writeAccount_code`: a write that keeps an account's nonempty code keeps it at its
  address, whatever the presence rule.

The only code writers of a history are then a creation's code deposit (at the created account,
which held no code), EIP-7702 authorisations (J10 keeps contract code) and the settlement's
self-destruct erasure.
-/

namespace Blanc.Chain

open Jaune

/-- A write that keeps an account's nonempty code keeps it at its address, under any rule. -/
theorem State.get_writeAccount_code (w : State) (r : EmptyRule) (a : Address) (f : Account → Account)
    (hf : (f (w.get a)).code = (w.get a).code) (hc : (w.get a).code.size ≠ 0) :
    ((w.writeAccount r a f).get a).code = (w.get a).code := by
  have key : ∀ c : Bool, (c = true → (f (w.get a)).code.size = 0) →
      (State.get (if c = true then w.erase a else w.insert a (f (w.get a))) a).code = (w.get a).code := by
    intro c h
    split
    · rename_i he
      exact absurd (hf ▸ h he) hc
    · rw [State.get_insert_self, hf]
  cases r
  · exact key _ fun he => (of_decide_eq_true he).1
  · exact key _ fun he => by cases he
  · exact key _ fun he => by rw [of_decide_eq_true he]; rfl
  · exact key _ fun he => by
      rw [Bool.and_eq_true] at he
      rw [of_decide_eq_true he.2]; rfl

/-- The walk relation: account `a` holds the nonempty code `C`. -/
def CodeRel (a : Address) (C : ByteArray) (st : State) (_τ : TransientStorage) : Prop :=
  (st.get a).code = C ∧ C.size ≠ 0

/-- The relation is closed under the writes of a frame at **any** recipient. -/
theorem codeRel_closed (a : Address) (C : ByteArray) (ctx : CallContext) : Closed (CodeRel a C) ctx where
  storage _ st τ k v h := by
    by_cases hb : ctx.recipient = a
    · subst hb
      exact ⟨(State.get_writeAccount_code _ _ _ _ rfl (h.1 ▸ h.2)).trans h.1, h.2⟩
    · exact ⟨(congrArg Account.code (State.get_writeAccount_ne _ _ hb _)).trans h.1, h.2⟩
  transient _ st τ k v h := h
  nonce _ st τ h := by
    by_cases hb : ctx.recipient = a
    · subst hb
      exact ⟨(State.get_writeAccount_code _ _ _ _ rfl (h.1 ▸ h.2)).trans h.1, h.2⟩
    · exact ⟨(congrArg Account.code (State.get_writeAccount_ne _ _ hb _)).trans h.1, h.2⟩
  balance _ st τ b v h :=
    ⟨(State.setBalance_get_protected (Or.inr (h.1 ▸ h.2)) b v).2.1.trans h.1, h.2⟩
  present _ st τ b v h := by
    by_cases hb : b = a
    · subst hb
      rw [CodeRel, State.get_setPresent_self]
      exact h
    · rw [CodeRel, State.get_setPresent_ne _ hb]
      exact h

/-- What a step's outcome keeps of `a`'s code `C`. -/
def StepCode (a : Address) (C : ByteArray) : Step → Prop
  | .next _ s => (s.world.state.get a).code = C
  | .exit e => (e.state.world.state.get a).code = C
  | .spawn child _ _ => (child.checkpoint.world.state.get a).code = C

/-- **A step keeps every nonempty code**, its frame's own recipient's included. -/
theorem step_code {a : Address} {r : Frame.Running} {out : Step}
    (hc : (r.state.world.state.get a).code.size ≠ 0) (hs : step r = .ok out) :
    StepCode a (r.state.world.state.get a).code out := by
  have h := step_wk (R := CodeRel a (r.state.world.state.get a).code) (codeRel_closed _ _ _) ⟨rfl, hc⟩ hs
  cases out with
  | next pc s => exact h.1
  | exit e => exact h.1
  | spawn child p pc => exact h.1

/-- Nonempty code is protection. -/
theorem protected_of_code {s : State} {a : Address} (hc : (s.get a).code.size ≠ 0) : s.Protected a :=
  Or.inr hc

/-- **No creation enters at an account holding code** (J11): a spawned creation's recipient differs
from every account holding code at the spawning step's start. -/
theorem create_recipient_ne {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat} {a : Address}
    (hs : step r = .ok (.spawn child p pc)) (hc : (r.state.world.state.get a).code.size ≠ 0) :
    child.message.kind = .call ∨ child.message.context.recipient ≠ a := by
  rcases hk : child.message.kind with _ | _
  · exact Or.inl rfl
  · refine Or.inr fun he => ?_
    have h1 := (create_fresh r child p pc hs hk).1
    have h2 : (child.checkpoint.world.state.get a).code = (r.state.world.state.get a).code :=
      step_code (out := .spawn child p pc) hc hs
    rw [he, h2] at h1
    exact hc h1

/-- **Entering a spawned child keeps every nonempty code** of the spawning step's start, to the
entered frame and to the world of a child that succeeded at entry. -/
theorem enter_code {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat} {a : Address}
    (hs : step r = .ok (.spawn child p pc)) (hc : (r.state.world.state.get a).code.size ≠ 0) :
    (∀ cr, enter child = .run cr → (cr.state.world.state.get a).code = (r.state.world.state.get a).code) ∧
      (∀ out gas meters w sub trail, enter child = .done (.ok (.success out gas meters w sub trail)) →
        (w.state.get a).code = (r.state.world.state.get a).code) := by
  have h2 : (child.checkpoint.world.state.get a).code = (r.state.world.state.get a).code :=
    step_code (out := .spawn child p pc) hc hs
  have hp : child.checkpoint.world.state.Protected a := protected_of_code (by rw [h2]; exact hc)
  obtain ⟨e1, e2⟩ := enter_keeps a child hp (create_recipient_ne hs hc)
  exact ⟨fun cr h => (e1 cr h).code.trans h2, fun out gas meters w sub trail h =>
    (e2 out gas meters w sub trail h).code.trans h2⟩

end Blanc.Chain
