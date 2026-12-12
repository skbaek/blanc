import Blanc.Composition.Uniswap.V4.Headline.WithdrawalTx

/-!
# The block admits the deterministic withdrawal transaction

`Lp.withdrawalTx_admitted`: from `Lp.SignsFor` and `Lp.CanPay`, the block in progress admits
`Lp.withdrawalTx` as its next transaction, with the owner as sender and the intrinsic gas
`Lp.withdrawalIntrinsic`. It walks `Transaction.admit`: the transaction-trie entry, the validation
sender (the constant `0` under a manager's fork, which has no state gas), `validateTransaction`,
and `checkTransaction`. Each part of `Lp.CanPay` discharges one check; the chain id, the nonce,
the absence of blobs and of an authorization list, and the receiver hold by the transaction's
construction. The signature determines the recovered sender and leaves the intrinsic gas
unchanged.

`Lp.sendsAs_of_sendsWith` is the bridge from the headline's `Lp.SendsWith` to the `SendsAs` the
proofs consume, for the admission `Lp.withdrawalTx_admitted` gives. Its gas part is the one-line
`Lp.coversGas_of_coversGasFor`.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- The validation sender of the withdrawal is the constant `0`: the landing block's fork has no
state gas. -/
theorem Lp.withdrawalTx_validationSender {hist : History} (landing : BlockInProgress hist)
    (held : Holding) (ask : Ask) (choice : Lp.TxChoice) (sig : Lp.Signature) :
    recoverValidationSender landing.block (Lp.withdrawalTx landing held ask choice sig) = .ok 0 := by
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  unfold recoverValidationSender
  rw [noGas]

/-- `validateTransaction` accepts the withdrawal, with any validation sender, and returns its
intrinsic gas and calldata floor (`Lp.withdrawalIntrinsic`). Uses `Lp.CanPay`'s gas cap (3),
nonce (6) and intrinsic-gas (7) parts; the initcode bound holds since the transaction has a
receiver. -/
theorem Lp.withdrawalTx_validate {hist : History} (landing : BlockInProgress hist)
    (held : Holding) (ask : Ask) (choice : Lp.TxChoice) (sig : Lp.Signature) (sender : Address)
    (pay : Lp.CanPay landing held ask choice sig) :
    validateTransaction landing.block.rules (Lp.withdrawalTx landing held ask choice sig) sender =
      .ok (Lp.withdrawalIntrinsic landing held ask choice sig) := by
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨_, _, cap, _, _, nonce, intrinsic⟩ := pay
  rw [validateTransaction_sender_congr_none noGas (s2 := held.owner)]
  unfold validateTransaction
  rw [noGas]
  have hgas : ¬ (max (Lp.withdrawalIntrinsic landing held ask choice sig).1
      (Lp.withdrawalIntrinsic landing held ask choice sig).2 >
        (Lp.withdrawalTx landing held ask choice sig).gasLimit) := Nat.not_lt.mpr intrinsic
  have hnonce : ¬ ((Lp.withdrawalTx landing held ask choice sig).nonce = UInt64.max) := nonce
  have hinit : checkInitcodeLimit landing.block.rules
      (Lp.withdrawalTx landing held ask choice sig).type.to?
      (Lp.withdrawalTx landing held ask choice sig).data.length = .ok () := by
    unfold checkInitcodeLimit checkInitcodeSize
    split <;> rfl
  unfold Lp.withdrawalIntrinsic at hgas
  simp only [hgas, ↓reduceIte]
  cases hm : landing.block.rules.tx.maxGas with
  | none => simp only [hnonce, ↓reduceIte, hinit]; rfl
  | some m =>
    have hcap : checkTransactionGasCap landing.block.rules.tx
        (Lp.withdrawalTx landing held ask choice sig).gasLimit = .ok () := by
      unfold checkTransactionGasCap checkTransactionGasLimit
      rw [hm]
      simp only [Lp.withdrawalTx, gt_iff_lt, Nat.not_lt.mpr (cap m hm), ↓reduceIte]
    simp only [hnonce, ↓reduceIte, hinit, hcap]
    rfl

/-- `checkTransaction` accepts the withdrawal, against any block output with the block's gas used so
far, and records the owner as its sender. Uses `Lp.SignsFor` (the sender) and `Lp.CanPay`'s fee (1),
block room (2), balance (4) and sender-code (5) parts; the chain id, the nonce, the absence of
blobs and of an authorization list, and the receiver hold by construction. -/
theorem Lp.withdrawalTx_check {hist : History} (landing : BlockInProgress hist)
    (held : Holding) (ask : Ask) (choice : Lp.TxChoice) (sig : Lp.Signature) (bout : BlockOutput)
    (used : bout.blockGasUsed = landing.txs.final.executionGasUsed)
    (signs : Lp.SignsFor landing held ask choice sig) (pay : Lp.CanPay landing held ask choice sig) :
    ∃ rest, checkTransaction landing.block landing.state bout
      (Lp.withdrawalTx landing held ask choice sig) = .ok (held.owner, rest) := by
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨⟨prio, base⟩, room, _, funds, code, _, _⟩ := pay
  have hlim : checkTransactionGasLimits landing.block bout
      (Lp.withdrawalTx landing held ask choice sig) = .ok 0 := by
    unfold checkTransactionGasLimits
    simp only [noGas, used, getTotalBlobGas, Lp.withdrawalTx, gt_iff_lt, Nat.not_lt.mpr room,
      Nat.not_lt_zero, ↓reduceIte]
  have hchain : checkTransactionChainId landing.block
      (Lp.withdrawalTx landing held ask choice sig) = .ok () := by
    unfold checkTransactionChainId
    simp only [Lp.withdrawalTx, ↓reduceIte]
  have hword : ¬ (choice.gasLimit * choice.maxFee > U256.max.toNat) := by
    have hb := U256.toNat_lt (landing.state.get held.owner).balance
    rw [show U256.max.toNat = 2 ^ 256 - 1 by decide]
    omega
  have hfee : checkTransactionGasFee landing.block (Lp.withdrawalTx landing held ask choice sig) =
      .ok (min choice.maxPriorityFee (choice.maxFee - landing.block.baseFeePerGas) +
        landing.block.baseFeePerGas, choice.gasLimit * choice.maxFee) := by
    unfold checkTransactionGasFee checkTransactionDynamicGasFee
    simp only [Lp.withdrawalTx, Nat.not_lt.mpr prio, Nat.not_lt.mpr base, hword, ↓reduceIte]
  have hacct : checkTransactionSenderAccountFor landing.block.rules (landing.state.get held.owner)
      (Lp.withdrawalTx landing held ask choice sig) (choice.gasLimit * choice.maxFee) = .ok () := by
    have hfunds : ¬ ((landing.state.get held.owner).balance.toNat <
        choice.gasLimit * choice.maxFee + (Lp.withdrawalTx landing held ask choice sig).value) := by
      simp only [Lp.withdrawalTx, Nat.add_zero]
      omega
    have hcode0 : checkTransactionSenderCode (landing.state.get held.owner) = .ok () := by
      unfold checkTransactionSenderCode
      rcases code with empty | ⟨_, valid⟩
      · simp only [empty, true_or, not_true_eq_false, ↓reduceIte]
      · simp only [valid, or_true, not_true_eq_false, ↓reduceIte]
    have hcode : checkTransactionSenderCodeFor landing.block.rules
        (landing.state.get held.owner) = .ok () := by
      unfold checkTransactionSenderCodeFor
      rcases code with empty | ⟨deleg, _⟩
      · cases landing.block.rules.delegationEnabled <;>
          simp only [empty, hcode0, Bool.false_eq_true, ↓reduceIte]
      · simp only [deleg, hcode0, ↓reduceIte]
    unfold checkTransactionSenderAccountFor checkTransactionSenderAccount
    simp only [Lp.withdrawalTx, gt_iff_lt, lt_irrefl, ↓reduceIte] at hfunds ⊢
    simp only [hfunds, ↓reduceIte, hcode0, hcode, bind, Except.bind]
  have hblob : ∀ m, checkTransactionBlobData landing.block
      (Lp.withdrawalTx landing held ask choice sig) m = .ok (m, []) := fun _ => rfl
  have hrecv : checkTransactionReceiver (Lp.withdrawalTx landing held ask choice sig) = .ok () := rfl
  have hauth : checkTransactionAuthorizationList (Lp.withdrawalTx landing held ask choice sig) =
      .ok () := rfl
  have hsender : recoverSender landing.block.chainId (Lp.withdrawalTx landing held ask choice sig) =
      .ok held.owner := signs
  unfold checkTransaction
  simp only [hlim, hchain, hfee, hsender, hblob, hrecv, hauth, hacct, Except.mapError, bind,
    Except.bind]
  exact ⟨_, rfl⟩

/-- **The block admits the withdrawal transaction, with the owner as sender.** From the provider's
signature (`Lp.SignsFor`, used only as the sender it recovers) and `Lp.CanPay`, the block in
progress admits `Lp.withdrawalTx` as its next transaction; the admission records the owner as
sender and the intrinsic gas `Lp.withdrawalIntrinsic`. The landing block's fork is a manager's fork
(`landing.fork_mem`), so it has no state gas. -/
theorem Lp.withdrawalTx_admitted {hist : History} (landing : BlockInProgress hist)
    (held : Holding) (ask : Ask) (choice : Lp.TxChoice) (sig : Lp.Signature)
    (signs : Lp.SignsFor landing held ask choice sig) (pay : Lp.CanPay landing held ask choice sig) :
    ∃ admitted, AdmittedNext landing (Lp.withdrawalTx landing held ask choice sig) admitted ∧
      admitted.sender = held.owner ∧
      admitted.intrinsicGas = (Lp.withdrawalIntrinsic landing held ask choice sig).1 := by
  obtain ⟨rest, hcheck⟩ := Lp.withdrawalTx_check landing held ask choice sig
    { landing.txs.final.toBlockOutput with
      transactionsTrie := landing.txs.final.toBlockOutput.transactionsTrie.insert
        (Rlp.Item.bytes landing.earlier.length.toBytes).toBytes
        (Lp.withdrawalTx landing held ask choice sig) } rfl signs pay
  unfold AdmittedNext Transaction.admit
  simp only [Lp.withdrawalTx_validationSender, Lp.withdrawalTx_validate _ _ _ _ _ _ pay, hcheck,
    Except.mapError, bind, Except.bind, pure, Except.pure]
  exact ⟨_, rfl, rfl, rfl⟩

/-! ## The bridge to `SendsAs` -/

/-- **The gas part of the bridge**: `Lp.CoversGasFor` is `CoversGas` for an admission that records
the intrinsic gas `Lp.withdrawalIntrinsic`. -/
theorem Lp.coversGas_of_coversGasFor {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {held : Holding} {ask : Ask} {choice : Lp.TxChoice}
    {sig : Lp.Signature} {admitted : Transaction.Admitted}
    (intrinsic : admitted.intrinsicGas = (Lp.withdrawalIntrinsic landing held ask choice sig).1)
    (covers : Lp.CoversGasFor gasFigure landing held ask choice sig) :
    CoversGas gasFigure landing (Lp.withdrawalTx landing held ask choice sig) admitted held ask := by
  unfold CoversGas
  rw [intrinsic]
  exact covers

/-- **The bridge**: the headline's `Lp.SendsWith` gives `SendsAs` for the withdrawal transaction
and its admission, whichever admission record `admitted` the block makes of it (there is one,
`Lp.withdrawalTx_admitted`, and only one, `admittedNext_unique`). Carrying the request and being a
fee-market transaction hold by construction. -/
theorem Lp.sendsAs_of_sendsWith {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {held : Holding} {ask : Ask} {choice : Lp.TxChoice}
    {sig : Lp.Signature} {admitted : Transaction.Admitted}
    (sends : Lp.SendsWith gasFigure landing held ask choice sig)
    (admits : AdmittedNext landing (Lp.withdrawalTx landing held ask choice sig) admitted) :
    SendsAs gasFigure landing (Lp.withdrawalTx landing held ask choice sig) admitted held ask := by
  obtain ⟨amount, fits, notPast, signs, pay, covers⟩ := sends
  obtain ⟨admitted', admits', sender, intrinsic⟩ :=
    Lp.withdrawalTx_admitted landing held ask choice sig signs pay
  obtain rfl := admittedNext_unique admits admits'
  exact ⟨amount, fits, admits, sender, notPast, Lp.withdrawalTx_feeMarket landing held ask choice sig,
    Lp.withdrawalTx_carries landing held ask choice sig, Lp.coversGas_of_coversGasFor intrinsic covers⟩

/-- The headline's `Lp.SendsWith` gives `Sends` for the withdrawal transaction. -/
theorem Lp.sends_of_sendsWith {gasFigure : Lp.GasFigure} {hist : History}
    {landing : BlockInProgress hist} {held : Holding} {ask : Ask} {choice : Lp.TxChoice}
    {sig : Lp.Signature} (sends : Lp.SendsWith gasFigure landing held ask choice sig) :
    Sends gasFigure landing (Lp.withdrawalTx landing held ask choice sig) held ask := by
  obtain ⟨admitted, admits, -, -⟩ :=
    Lp.withdrawalTx_admitted landing held ask choice sig sends.2.2.2.1 sends.2.2.2.2.1
  exact ⟨admitted, Lp.sendsAs_of_sendsWith sends admits⟩

end Blanc.V4.Headline
