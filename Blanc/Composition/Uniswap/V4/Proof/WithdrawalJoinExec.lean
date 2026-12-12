import Blanc.Composition.Uniswap.V4.Headline.Integrity
import Blanc.Composition.Uniswap.V4.Proof.IntegrityInv
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinHeadlinePremises
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinTx

/-!
# The withdrawal's transaction at the execution level

Three facts that join the headline's premises to the transaction's own call:

* **The transaction's call runs** (`Lp.isRunAs_of_sendsAs`): once the owner sends the withdrawal
  as the block's next transaction (`SendsAs`), there is a run of its top-level call
  (`IsRunAs`). The fee debit cannot fail, as admission checked the sender's balance against it
  (`admit_facts`); preparing the call cannot fail, as a fee-market transaction carries no
  authorization list; and the call enters code, as it moves no value and the position manager's
  address is no precompile under the block's fork. No premise beyond `SendsAs` is needed: the
  block in progress carries its fork (`BlockInProgress.fork_mem`), so the rules have no state
  gas and no precompile at the position manager.
* **The position where the call starts is the one where the transaction starts**
  (`Lp.samePosition_at_call`): preparing and entering the transaction keeps the storage of every
  account holding code, and both contracts hold their code there (from `UnderManagerForks` and
  the freshness parts of `ReadAtBlockEnds`). `Lp.samePosition_at_call_of_integrity` takes
  integrity's conclusion (`ClosedAndSameThroughout`) in its own form and gives the join's
  `SamePosition` at the call's world.
* **Currency 1 is the book's token** (`Lp.currency1_token_of_headline`), as in
  `Lp.joinPremises_of_headline'`.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof

/-! ### The transaction's call runs -/

/-- A fee-market transaction carries no authorization list. -/
theorem Lp.authorizationList_of_feeMarket {tx : Jaune.Transaction} (fee : Lp.FeeMarket tx) :
    tx.authorizationList = [] := by
  unfold Lp.FeeMarket at fee
  unfold Transaction.authorizationList
  split
  · next h =>
    rw [h] at fee
    exact fee.elim
  · rfl

/-- **An admitted transaction is prepared**: admission checked the sender's balance against the
up-front fee (`admit_facts`), so the fee debit after the nonce increment succeeds. -/
theorem Lp.transactionPrepare_ok {block : BlockContext} {σ : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {adm : Transaction.Admitted}
    (noGas : block.rules.stateGas = none)
    (admits : Transaction.admit block σ bout tx index = .ok adm) :
    ∃ prep, Transaction.prepare block σ adm tx = .ok prep := by
  have fee := (admit_facts noGas admits).fee
  unfold Transaction.prepare
  have paid : ∃ s, (σ.incrementNonce adm.sender).subtractBalance adm.sender
      (tx.gasLimit * adm.effectiveGasPrice +
        (if tx.isEip4844 then calculateDataFee block.rules.blob block.excessBlobGas tx else 0)).toU256 =
      some s := by
    generalize (tx.gasLimit * adm.effectiveGasPrice +
      (if tx.isEip4844 then calculateDataFee block.rules.blob block.excessBlobGas tx else 0)) = F at fee ⊢
    unfold State.subtractBalance
    split
    · next short =>
      refine absurd short ?_
      rw [U256.lt_iff_toNat_lt_toNat, U256.toNat_toU256_of_lt
        (lt_of_le_of_lt fee (U256.toNat_lt _))]
      change ¬ ((σ.incrementNonce adm.sender).get adm.sender).balance.toNat < _
      rw [State.incrementNonce_get_balance]
      exact Nat.not_lt.mpr fee
    · exact ⟨_, rfl⟩
  obtain ⟨s, hs⟩ := paid
  simp only [hs, Option.toExcept, bind, Except.bind]
  exact ⟨_, rfl⟩

/-- **What a transaction to `dest` prepares, for entering its call**: the message moves the
transaction's value, its code address is `dest`, and precompiles are not disabled. -/
theorem Lp.transactionPrepare_entry {block : BlockContext} {σ : State} {tx : Jaune.Transaction}
    {adm : Transaction.Admitted} {prep : Transaction.Prepared} {dest : Address}
    (hto : tx.type.to? = some dest) (hp : Transaction.prepare block σ adm tx = .ok prep) :
    prep.input.message.context.value = tx.value.toU256 ∧ prep.input.message.codeAddress = some dest ∧
      prep.input.message.disablePrecompiles = false := by
  unfold Transaction.prepare at hp
  obtain ⟨st, _, hp⟩ := Except.bind_eq_ok hp
  cases hp
  refine ⟨?_, ?_, ?_⟩
  all_goals simp only [hto]

/-- A top-level call without state gas and with no authorization list is prepared as its message
and checkpoint after top-level delegation is resolved. -/
theorem Lp.topPrepare_call_ok {input : TopLevel.Input}
    (noGas : input.message.context.block.rules.stateGas = none) (call : input.message.kind = .call)
    (auths : input.authorizationList = []) :
    TopLevel.prepare input = .ok (.frame (TopLevel.resolveCodeDelegation input).message
      (TopLevel.resolveCodeDelegation input).checkpoint 0) := by
  simp only [TopLevel.prepare, noGas, TopLevel.prepareWithoutStateGas, call,
    TopLevel.applyAuthorizations, auths, List.isEmpty_nil, Bool.or_true, ↓reduceIte]
  rfl

/-- **Resolving top-level delegation** keeps the message's value and block, and either disables
precompiles or keeps the code address. -/
theorem Lp.resolveCodeDelegation_entry (input : TopLevel.Input) :
    (TopLevel.resolveCodeDelegation input).message.context.value = input.message.context.value ∧
      (TopLevel.resolveCodeDelegation input).message.context.block = input.message.context.block ∧
      ((TopLevel.resolveCodeDelegation input).message.disablePrecompiles = true ∨
        ((TopLevel.resolveCodeDelegation input).message.codeAddress = input.message.codeAddress ∧
          (TopLevel.resolveCodeDelegation input).message.disablePrecompiles =
            input.message.disablePrecompiles)) := by
  unfold TopLevel.resolveCodeDelegation
  dsimp only
  split
  · exact ⟨rfl, rfl, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨rfl, rfl, .inl rfl⟩

/-- **A frame that moves no value enters code** unless it targets a precompile it may run. -/
theorem Lp.enterWith_run_of_value_zero {f : Frame} (value : f.message.context.value = 0)
    (code : f.message.disablePrecompiles = true ∨
      ∀ a, f.message.codeAddress = some a → ¬ f.message.context.block.rules.isPrecompile a) :
    ∃ running, enterWith f f.checkpoint = .run running := by
  unfold enterWith Message.transfer
  simp only [value, ne_eq, not_true_eq_false, and_false, ↓reduceIte]
  split
  · next a ha =>
    rcases code with off | notPre
    · simp only [off, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
    · have := notPre a ha
      simp only [this, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

/-- **The transaction's call runs.** The owner sends the withdrawal as the block's next
transaction (`SendsAs`); then the transaction is prepared and its call enters code, as some run
`execution` (`IsRunAs`). Only three of `SendsAs`'s parts are read: the block admits the
transaction (so the fee debit succeeds), it is a fee-market transaction (no authorization list),
and it carries the request to the position manager with no value (so entering moves no value and
targets no precompile under the block's fork, `BlockInProgress.fork_mem`). -/
theorem Lp.isRunAs_of_sendsAs {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} (sends : SendsAs gasFigure landing tx admitted held ask) :
    ∃ execution, IsRunAs landing tx admitted execution := by
  obtain ⟨-, -, admits, -, -, fee, carries, -⟩ := sends
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨prep, hp⟩ := Lp.transactionPrepare_ok noGas admits
  obtain ⟨hto, hvalue, -⟩ := carries
  obtain ⟨kind, -, -, -, -, -, -, blockEq, authsEq, -, -⟩ := Lp.transactionPrepare_call hto hp
  obtain ⟨value, codeAddress, enabled⟩ := Lp.transactionPrepare_entry hto hp
  have framed := Lp.topPrepare_call_ok (by rw [blockEq]; exact noGas) kind
    (authsEq.trans (Lp.authorizationList_of_feeMarket fee))
  have notPre : ¬ landing.block.rules.isPrecompile Posm.addr :=
    (forks_notPrecompile _ landing.fork_mem).2
  have entry : ∃ running, enterWith ⟨(TopLevel.resolveCodeDelegation prep.input).message,
      (TopLevel.resolveCodeDelegation prep.input).checkpoint⟩
      (TopLevel.resolveCodeDelegation prep.input).checkpoint = .run running := by
    obtain ⟨sameValue, sameBlock, off⟩ := Lp.resolveCodeDelegation_entry prep.input
    refine Lp.enterWith_run_of_value_zero ?_ ?_
    · change (TopLevel.resolveCodeDelegation prep.input).message.context.value = 0
      rw [sameValue, value, hvalue]
      rfl
    · change (TopLevel.resolveCodeDelegation prep.input).message.disablePrecompiles = true ∨
        ∀ a, (TopLevel.resolveCodeDelegation prep.input).message.codeAddress = some a →
          ¬ (TopLevel.resolveCodeDelegation prep.input).message.context.block.rules.isPrecompile a
      rcases off with off | ⟨sameCode, -⟩
      · exact .inl off
      · refine .inr fun a ha => ?_
        rw [sameCode, codeAddress] at ha
        cases ha
        rw [sameBlock, blockEq]
        exact notPre
  obtain ⟨running, entered⟩ := entry
  exact ⟨⟨_, running, entered⟩, prep, _, ⟨hp, 0, framed⟩,
    TopLevel.Execution.frame_topLevelExecution? ⟨_, running, entered⟩⟩

/-- **The withdrawal's transaction runs**: `Sends` gives a run of its call (`IsRun`). -/
theorem Lp.isRun_of_sends {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {held : Holding} {ask : Ask}
    (sends : Sends gasFigure landing tx held ask) : ∃ execution, IsRun landing tx execution := by
  obtain ⟨admitted, sendsAs⟩ := sends
  obtain ⟨execution, run⟩ := Lp.isRunAs_of_sendsAs sendsAs
  exact ⟨execution, admitted, sendsAs.2.2.1, run⟩

/-! ### The position where the call starts -/

/-- **Preparing and entering the transaction keeps the storage of an account holding code**: the
fee debit and nonce increment touch only the sender's balance and nonce, and entering a call that
moves no value from the prepared checkpoint keeps every protected account. -/
theorem Lp.entryStorage_of_prepares {block : BlockContext} {σ : State} {tx : Jaune.Transaction}
    {adm : Transaction.Admitted} {prep : Transaction.Prepared} {f : Frame} {cd : Bytes}
    {execution : TopLevel.Execution} {a : Address}
    (noGas : block.rules.stateGas = none) (fee : Lp.FeeMarket tx) (carries : Lp.Carries tx cd)
    (hposm : σ.getCode Posm.addr = Posm.code)
    (prepares : Lp.Prepares block σ tx adm prep f) (entry : f.topLevelExecution? = some execution)
    (size : (σ.getCode a).size ≠ 0) :
    (execution.running.state.world.state.get a).storage = (σ.get a).storage := by
  obtain ⟨kind, -, -, -, -, -, -, -, checkpoint, -⟩ :=
    Lp.prepare_frame_of_carries noGas fee carries hposm prepares
  obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some entry
  have atInput := (transaction_prepare_code size rfl prepares.1).2.2
  rw [← checkpoint] at atInput
  have kept := (enterWith_keeps_account a f f.checkpoint (protected_of_code ?_) (.inl kind)).1
    running entered
  · refine kept.storage.trans ?_
    rw [checkpoint]
    exact transaction_prepare_storageUnchanged size prepares.1
  · change (f.checkpoint.world.state.getCode a).size ≠ 0
    rw [atInput]
    exact size

/-- **The position where the transaction's call starts is the one where the transaction
starts.** Both contracts hold their code where the transaction starts, so preparing and entering
it keeps their storage (`Lp.entryStorage_of_prepares`), and `SamePosition` reads only that
storage (`SameBooks.samePosition`). -/
theorem Lp.samePosition_at_call {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {t : U256} {read : World}
    (code : landing.state.getCode manager = managerCode ∧ landing.state.getCode Posm.addr = Posm.code)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution) (same : SamePosition t read landing.world) :
    SamePosition t read execution.running.state.world := by
  obtain ⟨-, -, -, -, -, fee, carries, -⟩ := sends
  obtain ⟨prep, f, prepares, entry⟩ := run
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have storage : ∀ {a : Address}, (landing.state.getCode a).size ≠ 0 →
      (execution.running.state.world.state.get a).storage = (landing.state.get a).storage :=
    fun size => Lp.entryStorage_of_prepares noGas fee carries code.2 prepares entry size
  refine SameBooks.samePosition (SameBooks.of_storage (storage ?_) (storage ?_)) same
  · rw [code.2]
    exact Posm.code_size_ne
  · rw [code.1]
    exact managerCode_size_ne

/-- **Integrity's conclusion gives the join's `SamePosition` at the call.** Integrity
(`v4_position_kept_throughout`) concludes `ClosedAndSameThroughout` for the world `read` at the
end of block `readAt`; its first part is the position as read where the transaction starts.
Transported to where the transaction's call starts (`Lp.samePosition_at_call`), with the two
contracts' code there from `UnderManagerForks` and the freshness parts of `ReadAtBlockEnds`
(`Lp.managerInPlace_of_fresh`, `Lp.posmInPlace_of_fresh`), it is the join's `same` premise. -/
theorem Lp.samePosition_at_call_of_integrity {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {read : World}
    (forks : UnderManagerForks hist) (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution) (atRead : AtBlockEnd hist readAt read)
    (kept : ClosedAndSameThroughout hist readAt landing execution read held.t) :
    ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) execution.running.state.world := by
  intro _
  obtain ⟨_, rfl⟩ := atRead
  exact Lp.samePosition_at_call ⟨Lp.managerInPlace_of_fresh landing forks readEnds.1.1.1,
    Lp.posmInPlace_of_fresh landing forks readEnds.1.1.2⟩ sends run kept.1

/-! ### The token -/

/-- **Currency 1 is the book's token.** `CurrenciesBehave` names the book's token for currency 1
unless it is zero (ether); were it ether, its ether side would fit the ether in existence, and the
currencies read at the end of block `readAt` are in order (`Lp.currencies_ordered_of_read`, with
the hash premise from `CertainThroughout`), which would put currency 0 below zero. -/
theorem Lp.currency1_token_of_headline {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {execution : TopLevel.Execution}
    {books : RuleBooks} {depth : Nat} {plain : Prop}
    (forks : UnderManagerForks hist)
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask depth plain)
    (certain : CertainThroughout hist readAt landing execution held) :
    held.pool.currency1 = books.forCurrency1.token.addr := by
  have side := behave .token1
  by_cases ether : held.pool.currency1 = 0
  · simp only [currencyOf, ether, ↓reduceIte] at side
    have ordered := Lp.currencies_ordered_of_read forks read side.1.1 certain.2
    rw [ether] at ordered
    exact absurd ordered (Nat.not_lt_zero _)
  · simp only [currencyOf, ether, ↓reduceIte, RuleBooks.forSide] at side
    exact side.1.symm

end Blanc.V4
