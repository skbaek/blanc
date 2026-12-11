import Blanc.Uniswap.V4.Headline.Withdrawal
import Blanc.Uniswap.V4.Headline.Integrity

/-!
# The withdrawal transaction, determined by the provider's choices and the landing block

By the user's decision of 2026-12-11, the withdrawal's transaction is no longer bound by the
headline and constrained by a `Sends` premise. It is a function, `Lp.withdrawalTx`, of the block
in progress it lands in, the position as read, the ask, what the provider picks freely (her fees
and gas limit, `Lp.TxChoice`), and her signature (`Lp.Signature`). The signature enters the
statement only through `Lp.SignsFor`: the sender Jaune recovers from the transaction is the
owner. A later theorem (sign with a key, recover the key's address) can discharge that premise
with nothing else changing.

`Lp.CanPay` lists the remaining conditions of the block's admission check, one named part each;
the checks that hold for this transaction by construction are named in its docstring instead.
That the block admits the transaction with the owner as sender, from `Lp.SignsFor` and
`Lp.CanPay`, is a lemma proved separately.

The withdrawal statement over the transaction so determined, `v4_withdraws_headline`, stood here
from 2026-12-11 and was deleted on 2026-12-12 by the user's decision of 2026-12-11: the pays form
(`v4_withdrawal_pays_headline`, `Headline/WithdrawalPays.lean`) is the only transaction-level
withdrawal headline, and concludes its `Withdrawn`. The definitions here are what that statement
reads. **Definitions only.**
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-! ## 1. What the provider picks, and her signature -/

/-- **What the provider picks freely for her transaction**: its fees and its gas limit. Chosen.
Everything else in the transaction is fixed by the landing block, the position and the ask. -/
structure Lp.TxChoice where
  /-- The most she pays per unit of gas to the block's beneficiary, above the base fee
  (`maxPriorityFeePerGas`). -/
  maxPriorityFee : Nat
  /-- The most she pays per unit of gas in all (`maxFeePerGas`). -/
  maxFee : Nat
  /-- The transaction's gas limit. -/
  gasLimit : Nat

/-- **A transaction signature**: its three fields, typed as a Jaune transaction's (`v` the
recovery parity for a typed transaction, `r` and `s` as bytes). -/
structure Lp.Signature where
  /-- The recovery parity (`yParity`). -/
  v : Nat
  /-- The signature's `r`. -/
  r : Bytes
  /-- The signature's `s`. -/
  s : Bytes

/-- A signature with every field empty. Only a placeholder where a definition does not read the
signature (`Lp.withdrawalIntrinsic`). -/
def Lp.Signature.blank : Lp.Signature := ⟨0, [], []⟩

/-! ## 2. The transaction -/

/-- **The withdrawal transaction** for a block in progress, a position as read, an ask, the
provider's choice of fees and gas limit, and her signature: a fee-market (EIP-1559) transaction
under the landing block's chain id, with the owner's nonce where the block's next transaction
starts, sent to the position manager with no value, carrying the withdrawal request for the ask
(`requestOf`) and an empty access list. -/
def Lp.withdrawalTx {hist : History} (landing : BlockInProgress hist) (held : Holding) (ask : Ask)
    (choice : Lp.TxChoice) (sig : Lp.Signature) : Jaune.Transaction where
  nonce := (landing.state.get held.owner).nonce
  gasLimit := choice.gasLimit
  value := 0
  data := requestOf held ask
  v := sig.v
  r := sig.r
  s := sig.s
  type := .eip1559 landing.block.chainId choice.maxPriorityFee choice.maxFee (some Posm.addr) []

/-- The withdrawal transaction is a fee-market transaction. -/
theorem Lp.withdrawalTx_feeMarket {hist : History} (landing : BlockInProgress hist) (held : Holding)
    (ask : Ask) (choice : Lp.TxChoice) (sig : Lp.Signature) :
    Lp.FeeMarket (Lp.withdrawalTx landing held ask choice sig) :=
  trivial

/-- The withdrawal transaction carries the request for the ask: to the position manager, with no
value. -/
theorem Lp.withdrawalTx_carries {hist : History} (landing : BlockInProgress hist) (held : Holding)
    (ask : Ask) (choice : Lp.TxChoice) (sig : Lp.Signature) :
    Lp.Carries (Lp.withdrawalTx landing held ask choice sig) (requestOf held ask) :=
  ⟨rfl, rfl, rfl⟩

/-! ## 3. The signature -/

/-- **The provider signs the withdrawal as the owner**: the sender Jaune recovers from the
withdrawal transaction's signature, under the landing block's chain id, is the position's owner.
Conduct, of the provider, who holds the owner's key.

`recoverSender` is the recovery the block's admission check (`checkTransaction`) makes and whose
result it records as the sender. (`recoverValidationSender`, the other recovery in
`Transaction.admit`, feeds only the intrinsic-cost formula of forks with state gas; under the
manager's forks it is the constant `0`.) -/
def Lp.SignsFor {hist : History} (landing : BlockInProgress hist) (held : Holding) (ask : Ask)
    (choice : Lp.TxChoice) (sig : Lp.Signature) : Prop :=
  recoverSender landing.block.chainId (Lp.withdrawalTx landing held ask choice sig) = .ok held.owner

/-! ## 4. What the block's admission asks beyond the signature -/

/-- **The withdrawal's intrinsic gas and its EIP-7623 calldata floor**, by Jaune's own formula
(`Transaction.intrinsicGas`, the one `validateTransaction` applies), under the landing block's
rules. The formula does not read the signature (`withdrawalIntrinsic_eq`); it reads the sender
only under a fork with state gas, which the manager's forks are not
(`Transaction.intrinsicGas_sender_congr_none`), so it is the figure the admission records. -/
def Lp.withdrawalIntrinsic {hist : History} (landing : BlockInProgress hist) (held : Holding)
    (ask : Ask) (choice : Lp.TxChoice) : Nat × Nat :=
  Transaction.intrinsicGas landing.block.rules
    (Lp.withdrawalTx landing held ask choice Lp.Signature.blank) held.owner

/-- The intrinsic gas of the withdrawal transaction, whatever its signature. -/
theorem Lp.withdrawalIntrinsic_eq {hist : History} (landing : BlockInProgress hist) (held : Holding)
    (ask : Ask) (choice : Lp.TxChoice) (sig : Lp.Signature) :
    Lp.withdrawalIntrinsic landing held ask choice =
      Transaction.intrinsicGas landing.block.rules (Lp.withdrawalTx landing held ask choice sig)
        held.owner :=
  rfl

/-- **The owner can pay for the withdrawal in the landing block**: the conditions of the block's
admission check (`Transaction.admit`: `validateTransaction`, then `checkTransaction`) that the
withdrawal transaction does not meet by construction, besides the signature (`Lp.SignsFor`). They
are stated as the checks read under a fork without state gas, which every manager's fork is
(`managerForks_rules`, from `landing.fork_mem`). How each part is settled: read, at the landing
block (its header, and the owner's account where its next transaction starts), and chosen.

1. Her fees are in order against the block: the priority fee is at most the fee cap, and the base
   fee is at most the fee cap (`checkTransactionDynamicGasFee`). Chosen, against the base fee read
   from the header.
2. The block has room for it: its gas limit is at most the block's gas limit less the gas the
   block has used so far (`checkTransactionGasLimits`). Chosen, against the block as it is when
   the withdrawal's turn comes.
3. Its gas limit is within the transaction gas cap, under a fork that has one (EIP-7825: Osaka
   and later; `checkTransactionGasCap`). Chosen.
4. The owner's balance covers the gas limit at the fee cap (`checkTransactionSenderAccount`; the
   value is zero). This also keeps that product within a word, which the fee check asks. Read.
5. The owner's account has no code, or, under a fork with delegations (Prague and later), a
   delegation (`checkTransactionSenderCodeFor`). Read.
6. The owner's nonce is below `2^64 - 1` (`validateTransaction`). Read.
7. The gas limit covers the intrinsic gas and the EIP-7623 calldata floor
   (`validateTransaction`). Chosen.

Met by the transaction's construction, and so not parts: the chain id is the block's
(`checkTransactionChainId`); the nonce is the owner's (`checkTransactionSenderAccount`'s two
nonce checks); it carries no blobs (`checkTransactionGasLimits`' blob room,
`checkTransactionBlobData`), it has a receiver (`checkTransactionReceiver`, the initcode bound of
`checkInitcodeLimit`), and it has no authorization list (`checkTransactionAuthorizationList`);
under a fork without state gas the validation sender is the constant `0`
(`recoverValidationSender`); entering it in the transaction trie cannot fail. -/
def Lp.CanPay {hist : History} (landing : BlockInProgress hist) (held : Holding) (ask : Ask)
    (choice : Lp.TxChoice) : Prop :=
  (choice.maxPriorityFee ≤ choice.maxFee ∧ landing.block.baseFeePerGas ≤ choice.maxFee) ∧
    choice.gasLimit ≤ landing.block.gasLimit - landing.txs.final.toBlockOutput.blockGasUsed ∧
    (∀ cap, landing.block.rules.tx.maxGas = some cap → choice.gasLimit ≤ cap) ∧
    choice.gasLimit * choice.maxFee ≤ (landing.state.get held.owner).balance.toNat ∧
    ((landing.state.get held.owner).code.isEmpty = true ∨
      (landing.block.rules.delegationEnabled = true ∧
        isValidDelegation (landing.state.get held.owner).code)) ∧
    (landing.state.get held.owner).nonce ≠ UInt64.max ∧
    max (Lp.withdrawalIntrinsic landing held ask choice).1
      (Lp.withdrawalIntrinsic landing held ask choice).2 ≤ choice.gasLimit

/-! ## 5. The gas -/

/-- **The withdrawal's gas, less its intrinsic cost, covers the gas figure** for the fork, the
world the transaction lands in, the position as read and the ask (`Lp.GasFigure`). The intrinsic
cost is Jaune's (`Lp.withdrawalIntrinsic`), the one the block's admission records. -/
def Lp.CoversGasFor (gasFigure : Lp.GasFigure) {hist : History} (landing : BlockInProgress hist)
    (held : Holding) (ask : Ask) (choice : Lp.TxChoice) : Prop :=
  gasFigure landing.block.fork landing.world held ask ≤
    (allocateEvmGas landing.block.rules choice.gasLimit
      (Lp.withdrawalIntrinsic landing held ask choice).1).executionGas

/-! ## 6. The sending -/

/-- **The provider's withdrawal is in order for `landing`**, with fees and gas limit `choice` and
signature `sig`: the six parts below. That the block then admits it as its next transaction is a
theorem (`Lp.withdrawalTx_admitted`); that it is placed as the next transaction of `landing` is
conduct, of the provider and of whoever builds the block. How each part is settled: chosen, except
where noted.

1. The amount is at most the liquidity read.
2. The recipient fits (`RecipientFits`): it is neither contract, nor `1` or `2` (which the
   position manager reads as "the caller" and "the position manager itself"), and if the request
   names it by the sender's alias, it is the owner.
3. The landing block's timestamp is at most the deadline (`NotPastIn`). Read from its header;
   chosen.
4. She signs it as the owner (`Lp.SignsFor`): Jaune recovers the owner from it. Conduct, of the
   provider, who holds the owner's key.
5. The owner can pay for it in the landing block (`Lp.CanPay`): fees against the base fee, room
   in the block, the gas cap, the owner's balance, code and nonce, the intrinsic gas. Read and
   chosen.
6. Its gas covers the gas figure (`Lp.CoversGasFor`): the figure at the landing block's fork and
   world, for the position as read and the ask (`Headline/GasFigure.lean`).

That it is a fee-market transaction, sent to the position manager with no value and carrying the
request for the ask, holds by construction (`Lp.withdrawalTx_feeMarket`,
`Lp.withdrawalTx_carries`). That it is included is conduct, of the provider and of whoever builds
the block; the headline speaks of it once it is included. -/
def Lp.SendsWith (gasFigure : Lp.GasFigure) {hist : History} (landing : BlockInProgress hist)
    (held : Holding) (ask : Ask) (choice : Lp.TxChoice) (sig : Lp.Signature) : Prop :=
  ask.amount ≤ held.liquidity ∧ RecipientFits held ask ∧ NotPastIn ask.deadline landing.block ∧
    Lp.SignsFor landing held ask choice sig ∧ Lp.CanPay landing held ask choice ∧
    Lp.CoversGasFor gasFigure landing held ask choice

/-! ## 7. The conduct and hash premises over the span -/

/-- **From the reading through the withdrawal, the position is kept as read** (`KeptThroughout`,
for the world at the end of block `readAt`): every call by an account that may act on it leaves it
exactly the same and lets nobody new act on it, and no permit for it is accepted. Conduct.
(The user's decision of 2026-12-11: the withdrawal statement asked this, not the weaker
`LeftAloneThroughout`, until it was deleted on 2026-12-12.) -/
def KeptAsReadThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) : Prop :=
  ∀ read, AtBlockEnd hist readAt read → KeptThroughout hist readAt landing execution read held.t

/-- **The hash premise for whoever calls the position manager over the span**: each caller's
operator word for the owner is kept apart from what the position manager hashed (part 2 of
`SpanSlotsApart`). Virtually certain. -/
def CallersApartThroughout (hist : History) (readAt : Nat) (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) (held : Holding) : Prop :=
  ∀ read, AtBlockEnd hist readAt read → OverWithdrawalSpan hist readAt landing execution
    (CallersSlotsApartIn hist read held.t (didSoFar landing ++ [attempt execution]))

end Blanc.V4.Headline

