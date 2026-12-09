import Blanc.Chain.Ether
import Blanc.Chain.EtherMoves
import Blanc.Chain.WordsHistorySettlement

/-! Account balances at the native admission and settlement cuts of an accepted transaction. -/

namespace Blanc.Chain

open Jaune

private theorem senderAccount_code {rules : ForkRules} {acct : Account} {tx : Jaune.Transaction}
    {fee : Nat} (h : checkTransactionSenderAccountFor rules acct tx fee = .ok ()) :
    acct.code.isEmpty ∨ isValidDelegation acct.code := by
  unfold checkTransactionSenderAccountFor at h
  obtain ⟨_, hc, _⟩ := Except.bind_eq_ok h
  unfold checkTransactionSenderAccount at hc
  split at hc
  · cases hc
  · split at hc
    · cases hc
    · split at hc
      · cases hc
      · unfold checkTransactionSenderCode at hc
        split at hc
        · cases hc
        · exact Classical.byContradiction (by assumption)

/-- The actual admitted fee payer has empty code or a delegation designator. -/
theorem transaction_admitted_sender_code {block : BlockContext} {s : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {admitted : Transaction.Admitted}
    (h : Transaction.admit block s bout tx index = .ok admitted) :
    (s.getCode admitted.sender).isEmpty ∨ isValidDelegation (s.getCode admitted.sender) := by
  unfold Transaction.admit at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨⟨_, _⟩, _, h⟩ := Except.bind_eq_ok h
  dsimp only at h
  obtain ⟨⟨sender, _, _, _⟩, hc, h⟩ := Except.bind_eq_ok h
  dsimp only at h
  cases h
  unfold checkTransaction at hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨snd, _, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨⟨_, _⟩, _, hc⟩ := Except.bind_eq_ok hc
  dsimp only at hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨_, _, hc⟩ := Except.bind_eq_ok hc
  obtain ⟨⟨⟩, hsend, hc⟩ := Except.bind_eq_ok hc
  cases hc
  exact senderAccount_code (Except.mapError_eq_ok_iff.mp hsend)

/-- Native nonce and fee preparation records its caller, preserves account code,
and keeps any other account's balance. -/
theorem transaction_prepare_etherCuts {block : BlockContext} {s : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (h : Transaction.prepare block s admitted tx = .ok prepared) :
    prepared.input.message.context.caller = admitted.sender ∧
      prepared.input.message.transfersValue = true ∧
      (∀ a, prepared.input.checkpoint.world.state.getCode a = s.getCode a) ∧
      ∀ a, admitted.sender ≠ a → bal prepared.input.checkpoint.world.state a = bal s a := by
  unfold Transaction.prepare at h
  obtain ⟨paid, hpaid, h⟩ := Except.bind_eq_ok h
  have hsubtract : ∃ fee, (s.incrementNonce admitted.sender).subtractBalance admitted.sender fee = some paid := by
    unfold Option.toExcept at hpaid
    split at hpaid
    · cases hpaid
    · cases hpaid
      exact ⟨_, by assumption⟩
  obtain ⟨_, hfee⟩ := hsubtract
  cases h
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro a
    change (paid.get a).code = (s.get a).code
    rw [(State.of_subtractBalance hfee).2, State.setBalance_get_code, State.incrementNonce_get_code]
  · intro a hne
    change bal paid a = bal s a
    rw [(State.of_subtractBalance hfee).2]
    unfold bal
    rw [setBalance_balance, ite_eq_right hne, State.incrementNonce_get_balance]

private theorem bal_addBalance_ne {s : State} {a recipient : Address} {v : U256}
    (hne : recipient ≠ a) : bal (s.addBalance recipient v) a = bal s a := by
  unfold State.addBalance bal
  rw [setBalance_balance, ite_eq_right hne]

/-- An accepted transaction's exact refund cannot lower a balance. -/
theorem TxBound.refund_balance_mono {B : Nat} {run : Transaction.Result} (h : TxBound B run) (a : Address) :
    bal (run.messageResult.settlement run.entry).state a ≤ bal (refundState run) a := by
  by_cases ha : run.sender = a
  · rw [← ha, h.refund.2]
    exact Nat.le_add_right _ _
  · rw [refundState, bal_addBalance_ne ha]

/-- An accepted transaction's exact tip cannot lower a balance. -/
theorem TxBound.tip_balance_mono {B : Nat} {run : Transaction.Result} (h : TxBound B run) (a : Address) :
    bal (refundState run) a ≤ bal (tipState run) a := by
  by_cases ha : run.entry.message.context.block.coinbase = a
  · rw [← ha, h.tip.2]
    exact Nat.le_add_right _ _
  · rw [tipState, bal_addBalance_ne ha]

private theorem balance_destroyAccount_ne {s : State} {a b : Address} (h : b ≠ a) :
    bal (destroyAccount s b) a = bal s a := by
  unfold destroyAccount bal State.get
  rw [Std.TreeMap.getD_erase, ite_eq_right (fun he => h (compare_eq_iff_eq.mp he))]

/-- If the account holds code after a legacy deletion, the deletion preserved its balance. -/
theorem selfDestructStep_balance_of_code {rules : ForkRules} {s : State} {a b : Address}
    (hn : rules.stateGas = none) (hc : ((selfDestructStep rules s b).getCode a).size ≠ 0) :
    bal (selfDestructStep rules s b) a = bal s a := by
  have hb : b ≠ a := by
    intro he
    subst b
    unfold selfDestructStep State.getCode destroyAccount at hc
    rw [hn] at hc
    change (State.get (s.erase a) a).code.size ≠ 0 at hc
    rw [State.get_erase_self] at hc
    exact hc rfl
  unfold selfDestructStep
  rw [hn]
  exact balance_destroyAccount_ne hb

/-- An empty-account sweep preserves even the balance of the account it removes. -/
theorem sweepStep_balance {rules : ForkRules} (s : State) (a b : Address) :
    bal (sweepStep rules s b) a = bal s a := by
  unfold sweepStep
  split
  · split
    · rename_i hempty
      by_cases hb : b = a
      · subst b
        unfold destroyAccount bal
        rw [State.get_erase_self s a]
        rw [hempty.2.2.2]
        rfl
      · exact balance_destroyAccount_ne hb
    · rfl
  · rfl

/-- Under the block budget a withdrawal cannot lower any account's balance. -/
theorem withdrawalStep_balance_mono (s : State) (wd : Withdrawal) (a : Address)
    (h : totalEther s + wd.amount.toNat * 10 ^ 9 < 2 ^ 256) :
    bal s a ≤ bal (withdrawalStep s wd) a := by
  by_cases ha : wd.address = a
  · rw [← ha, withdrawal_credit_exact s wd h]
    exact Nat.le_add_right _ _
  · unfold withdrawalStep
    rw [bal_addBalance_ne ha]

end Blanc.Chain
