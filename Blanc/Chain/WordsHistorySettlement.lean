import Blanc.Chain.CodeHistoryStateCut
import Blanc.Chain.CodeHistoryOperationInput

/-!
# Persistent storage across non-interpreter state changes

Balance credits, fees, and a sweep of empty accounts preserve the storage of
an account with code. A native deletion preserves another account's storage.
If the deleted address itself has code in the result, it cannot have been the
address deleted by that step.
-/

namespace Blanc.Chain

open Jaune

/-- The persistent storage of one account is unchanged between two states. -/
def StorageUnchanged (a : Address) (before after : State) : Prop :=
  (after.get a).storage = (before.get a).storage

namespace StorageUnchanged

theorem refl (a : Address) (s : State) : StorageUnchanged a s s := rfl

theorem trans {a : Address} {s t u : State}
    (h : StorageUnchanged a s t) (h' : StorageUnchanged a t u) : StorageUnchanged a s u :=
  Eq.trans h' h

end StorageUnchanged

theorem addBalance_storageUnchanged (a : Address) {s : State} (hp : s.Protected a)
    (b : Address) (v : U256) : StorageUnchanged a s (s.addBalance b v) :=
  (State.setBalance_get_protected hp b (s.balance b + v)).1

private theorem get_destroyAccount_ne {s : State} {a b : Address} (h : b ≠ a) :
    (destroyAccount s b).get a = s.get a := by
  unfold destroyAccount State.get
  rw [Std.TreeMap.getD_erase, ite_eq_right (fun he => h (compare_eq_iff_eq.mp he))]

/-- Legacy deletion of another account leaves (a)'s persistent storage unchanged. -/
theorem selfDestructStep_storageUnchanged {rules : ForkRules} {s : State} {a b : Address}
    (hn : rules.stateGas = none) (h : b ≠ a) :
    StorageUnchanged a s (selfDestructStep rules s b) := by
  unfold selfDestructStep
  rw [hn]
  exact congrArg Account.storage (get_destroyAccount_ne h)

/-- If the address has nonempty code after a legacy deletion step, it was excluded from that
step's erasure. -/
theorem selfDestructStep_storageUnchanged_of_code {rules : ForkRules} {s : State} {a b : Address}
    (hn : rules.stateGas = none) (hc : ((selfDestructStep rules s b).getCode a).size ≠ 0) :
    StorageUnchanged a s (selfDestructStep rules s b) := by
  refine selfDestructStep_storageUnchanged hn (fun he => ?_)
  subst b
  unfold selfDestructStep State.getCode destroyAccount at hc
  rw [hn] at hc
  change (State.get (s.erase a) a).code.size ≠ 0 at hc
  rw [State.get_erase_self] at hc
  exact hc rfl

/-- An account with code cannot be swept as empty. -/
theorem sweepStep_storageUnchanged {rules : ForkRules} {s : State} {a : Address}
    (hc : (s.getCode a).size ≠ 0) (b : Address) : StorageUnchanged a s (sweepStep rules s b) := by
  unfold sweepStep
  split
  · split
    · rename_i he
      have hb : b ≠ a := fun h => hc (h ▸ he.2.1)
      exact congrArg Account.storage (get_destroyAccount_ne hb)
    · rfl
  · rfl

private theorem incrementNonce_storageUnchanged {s : State} {a : Address}
    (hc : (s.getCode a).size ≠ 0) (b : Address) : StorageUnchanged a s (s.incrementNonce b) := by
  by_cases hb : b = a
  · subst b
    unfold StorageUnchanged State.incrementNonce State.writeAccount
    dsimp only
    split
    · rename_i he
      exact (hc (of_decide_eq_true he).1).elim
    · rw [State.get_insert_self]
  · exact congrArg Account.storage (State.get_writeAccount_ne _ _ hb _)

/-- The accepted transaction's nonce and fee preparation preserve every storage slot of an
address holding nonempty code. -/
theorem transaction_prepare_storageUnchanged {block : BlockContext} {s : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    {a : Address} (hc : (s.getCode a).size ≠ 0)
    (h : Transaction.prepare block s admitted tx = .ok prepared) :
    StorageUnchanged a s prepared.input.checkpoint.world.state := by
  unfold Transaction.prepare at h
  obtain ⟨paid, hpaid, h⟩ := Except.bind_eq_ok h
  have hsubtract : ∃ fee, (s.incrementNonce admitted.sender).subtractBalance admitted.sender fee = some paid := by
    unfold Option.toExcept at hpaid
    split at hpaid
    · cases hpaid
    · cases hpaid
      exact ⟨_, by assumption⟩
  obtain ⟨fee, hfee⟩ := hsubtract
  cases h
  have hcode : ((s.incrementNonce admitted.sender).get a).code = (s.get a).code := by
    by_cases hb : admitted.sender = a
    · rw [hb, State.incrementNonce_get_code]
    · exact congrArg Account.code (State.get_writeAccount_ne _ _ hb _)
  have hp : (s.incrementNonce admitted.sender).Protected a := Or.inr (by rw [hcode]; exact hc)
  exact (incrementNonce_storageUnchanged hc admitted.sender).trans (by
    rw [StorageUnchanged, (State.of_subtractBalance hfee).2]
    exact (State.setBalance_get_protected hp admitted.sender _).1)

/-- A recorded transaction's prepared checkpoint has empty transient storage. -/
theorem transaction_prepare_transient_empty {block : BlockContext} {s : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (h : Transaction.prepare block s admitted tx = .ok prepared) :
    prepared.input.checkpoint.world.transientStorage = .empty := by
  unfold Transaction.prepare at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  rfl

/-- A native system message has empty transient storage at its initial checkpoint. -/
theorem systemRun_transient_empty {block : BlockContext} {s : State} {target : Address}
    {data : Bytes} {run : SystemCall.Result}
    (h : SystemCall.run block s target (s.getCode target) data = .ok run) :
    run.input.checkpoint.world.transientStorage = .empty := by
  unfold SystemCall.run at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  unfold TopLevel.systemInput
  dsimp only
  split <;> rfl

/-- The action at index (i) connects the two adjacent observations of its left scan. -/
theorem scanl_adjacent {α β : Type} (f : β → α → β) (xs : List α) (s : β)
    {i : Nat} {before after : β}
    (hb : (xs.scanl f s)[i]? = some before)
    (ha : (xs.scanl f s)[i + 1]? = some after) :
    ∃ x, xs[i]? = some x ∧ after = f before x := by
  rw [List.getElem?_succ_scanl, hb] at ha
  cases hx : xs[i]? with
  | none => simp only [hx, Option.bind_some, Option.map_none, reduceCtorEq] at ha
  | some x =>
    simp only [hx, Option.bind_some, Option.map_some, Option.some.injEq] at ha
    exact ⟨x, rfl, ha.symm⟩

end Blanc.Chain
