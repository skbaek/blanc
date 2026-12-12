import Blanc.Composition.Uniswap.V4.Headline.Withdrawal
import Jaune.FrameRun.Refund

/-!
# A fee-market transaction's successful call leaves a refund counter that is not negative

`v4_withdrawn_of_sends` needs, for the transaction's call, that a successful run leaves a refund
counter that is not negative (the one fault `Transaction.settle` can raise after a successful
call). Jaune proves it of a top-level frame (`Refund.runTop_refund_nonnegative`) that starts with a
refund that is not negative, a live recipient, and every account with code holding its storage
from the transaction's start (`Refund.Cover … []`). `Lp.refund_of_isRun` checks the three for a
fee-market transaction under the manager's forks (no state gas): such a transaction carries no
authorizations, so preparing it takes only the sender's nonce and fee, which touch no storage of an
account with code; and its call runs its recipient's own code.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Headline

/-- **What preparing a transaction hands its top-level input**, for the refund: the transaction's
start state as the original state, no refund yet, the transaction's own authorizations, a call
running its recipient's code, and every account with code holding its storage from the
transaction's start (the nonce and the fee touch only the sender, which keeps its storage while it
has code). -/
theorem Lp.transactionPrepare_refundFacts {block : BlockContext} {s : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prep : Transaction.Prepared}
    (hp : Transaction.prepare block s admitted tx = .ok prep) :
    prep.input.message.context.tx.originalState = s ∧ prep.input.checkpoint.refund = 0 ∧
      prep.input.authorizationList = tx.authorizationList ∧
      prep.input.message.context.block = block ∧
      (prep.input.message.kind = .call →
        prep.input.message.context.code =
          prep.input.checkpoint.world.state.getCode prep.input.message.context.recipient) ∧
      ∀ a, (prep.input.checkpoint.world.state.get a).code.size ≠ 0 →
        (prep.input.checkpoint.world.state.get a).storage = (s.get a).storage := by
  unfold Transaction.prepare at hp
  obtain ⟨paid, hpaid, hp⟩ := Except.bind_eq_ok hp
  have hsubtract : ∃ fee, (s.incrementNonce admitted.sender).subtractBalance admitted.sender fee =
      some paid := by
    unfold Option.toExcept at hpaid
    split at hpaid
    · cases hpaid
    · cases hpaid
      exact ⟨_, by assumption⟩
  obtain ⟨fee, hfee⟩ := hsubtract
  have paidEq := (State.of_subtractBalance hfee).2
  cases hp
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro kind
    cases target : tx.type.to? with
    | none => simp only [target, Option.isNone_none, ↓reduceIte, reduceCtorEq] at kind
    | some address => rfl
  · intro a coded
    change (paid.get a).code.size ≠ 0 at coded
    change (paid.get a).storage = (s.get a).storage
    subst paidEq
    rw [State.setBalance_get_code, State.incrementNonce_get_code] at coded
    have nonceCode : ((s.incrementNonce admitted.sender).get admitted.sender).code =
        (s.get admitted.sender).code := State.incrementNonce_get_code
    rw [State.setBalance_get_storage, ite_eq_right, State.incrementNonce_get_storage, ite_eq_right]
    all_goals
      rintro ⟨same, empty⟩
      subst same
      first
        | exact coded empty.1
        | exact coded (nonceCode ▸ empty.1)

/-- **Top-level preparation with no authorizations**, without state gas, keeps the checkpoint's
state, refund and the message's kind, recipient and transaction context, and starts a call's code
at the recipient's code or, when that code is a delegation (so not empty), at the delegate's. -/
theorem Lp.topLevelPrepare_noAuthorizations {input : TopLevel.Input} {m : Message}
    {cp : Frame.State} {refund : Nat}
    (noGas : input.message.context.block.rules.stateGas = none)
    (none : input.authorizationList = [])
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) :
    m.kind = input.message.kind ∧ cp.world.state = input.checkpoint.world.state ∧
      cp.refund = input.checkpoint.refund ∧ m.context.recipient = input.message.context.recipient ∧
      m.context.tx = input.message.context.tx ∧
      (m.context.code = input.message.context.code ∨ input.message.context.code.size ≠ 0) := by
  simp only [TopLevel.prepare, noGas, TopLevel.prepareWithoutStateGas] at h
  split at h
  · split at h <;> cases h
    exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
  · obtain ⟨⟨authorized, given⟩, applied, h⟩ := Except.bind_eq_ok h
    have kept : TopLevel.applyAuthorizations input = .ok (input, 0) := by
      unfold TopLevel.applyAuthorizations
      simp only [none, List.isEmpty_nil, Bool.or_true, ↓reduceIte]
    rw [kept] at applied
    cases applied
    cases h
    dsimp only [TopLevel.resolveCodeDelegation]
    split
    · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
    · rename_i address delegated
      refine ⟨rfl, rfl, rfl, rfl, rfl, Or.inr ?_⟩
      unfold ForkRules.delegatedCodeAddress getDelegatedCodeAddress at delegated
      split at delegated
      · split at delegated
        · rename_i valid
          rw [valid.1]
          decide
        · cases delegated
      · cases delegated

/-- **A fee-market transaction's call leaves a refund counter that is not negative** when it
succeeds, in a block under the manager's forks. -/
theorem Lp.refund_of_isRun {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (fee : Lp.FeeMarket tx) (run : IsRunAs landing tx admitted execution) :
    ∀ out gl sg w sub tr, execution.settled = .ok (.success out gl sg w sub tr) →
      0 ≤ sub.refund := by
  intro out gl sg w sub tr success
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨prep, f, ⟨hp, r, framed⟩, entry⟩ := run
  obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  have top : f.runTop = .ok (.success out gl sg w sub tr) := by
    rw [Frame.runTop_eq, entered]
    exact success
  clear success entered entry
  have noAuth : tx.authorizationList = [] := by
    unfold Lp.FeeMarket at fee
    unfold Transaction.authorizationList
    split
    · rename_i kind
      rw [kind] at fee
      exact fee.elim
    · rfl
  obtain ⟨orig, refund0, auth, block, codeOK, storage⟩ := Lp.transactionPrepare_refundFacts hp
  obtain ⟨kind, state, refundEq, recipient, txEq, code⟩ :=
    Lp.topLevelPrepare_noAuthorizations (by rw [block]; exact noGas) (by rw [auth]; exact noAuth)
      framed
  refine Refund.runTop_refund_nonnegative (fun a k _ coded original cleared => ?_) ?_ ?_ top
  · change (f.checkpoint.world.state.get a).code.size ≠ 0 at coded
    change (f.checkpoint.world.state.get a).storage.get k = 0 at cleared
    rw [state] at coded cleared
    rw [txEq, orig, ← storage a coded] at original
    exact absurd cleared original
  · rw [refundEq, refund0]
  · cases hk : prep.input.message.kind with
    | create => exact Or.inl (kind.trans hk)
    | call =>
      by_cases empty : (prep.input.checkpoint.world.state.getCode
          prep.input.message.context.recipient).size = 0
      · rcases code with same | nonempty
        · exact Or.inr (Or.inl (by rw [same, codeOK hk]; exact empty))
        · exact absurd (by rw [codeOK hk]; exact empty) nonempty
      · refine Or.inr (Or.inr (Or.inr ?_))
        change (f.checkpoint.world.state.get f.message.context.recipient).code.size ≠ 0
        rw [state, recipient]
        exact empty

end Blanc.V4
