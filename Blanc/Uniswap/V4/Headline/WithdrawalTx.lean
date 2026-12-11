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

`v4_withdraws_headline` is the withdrawal statement, over the transaction so determined. It moved
here from `Headline/Withdrawal.lean`, where its `tx` was bound and constrained by `Sends`.
**Statement only.**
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
(The user's decision of 2026-12-11: the headline asks this, not the weaker `LeftAloneThroughout`.) -/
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

/-! ## 8. The statement -/

/-- **Uniswap v4: a liquidity provider can withdraw.** The owner of a position reads it at the end
of a block: its pool, its liquidity, and whether it has a subscriber. If nobody who may act on the
position changes it or lets anybody new act on it from then on, then the transaction from the owner that carries the withdrawal
request for the position, an amount up to that liquidity and a recipient, wherever it lands in a
later block, runs; the recipient is paid exactly what the position is owed for that amount when
the removal starts, in each currency in which something is owed; the position's liquidity is lower
by exactly the amount; and the fees owed to it count afresh.

The transaction is determined (`Lp.withdrawalTx`): by the block it lands in, the position as read,
the ask, the fees and gas limit she picks, and her signature.

For a position with a subscriber the request first removes the subscriber, in the same
transaction. The subscriber is told and its code runs, with a fixed allowance of gas, but nothing
is asked of that code: whatever it does, short of the conduct below, the withdrawal goes through.

The statement, part by part, with how a reader standing at the end of a block settles each:

1. `UnderManagerForks`: every block of the history ran under one of the forks the manager has
   run under since it was deployed (Cancun, Prague, Osaka, BPO1, BPO2). Read, for the blocks so
   far; for the blocks still to come it bounds when the withdrawal lands: before the next fork
   not on the list activates, and forks are announced months ahead.
2. `ReadAtBlockEnds`: what is read: the two contracts fresh, each at a block no later than the
   reading, and the position at the end of block `readAt`. Read.
3. `SubscriberSetAtBlockEnd`: if the position has a subscriber, its subscriber's address is
   recorded at the end of block `readAt` (the deployed `unsubscribe` reverts when it is not).
   Read.
4. `Lp.SendsWith`: what she picks and signs is in order for a block in progress `landing`: the
   amount, the deadline, minima and recipient word she chose (the alias `1` pays herself), signed
   as the owner, with the owner's account able to pay for it there. Chosen, read and conduct. That
   the block admits it as its next transaction is a theorem (`Lp.withdrawalTx_admitted`); that it
   is placed there is conduct, of the provider and of whoever builds the block.
5. Then there is an `execution` of the transaction's top-level call (`IsRun`): everything that
   call did, from start to finish. The five parts that follow are about what happens in it, read
   from what it tried (`attempt`), so they are asked also of a withdrawal that would fail.
6. `KeptAsReadThroughout`: from the reading through the withdrawal, every call by an account that
   may act on the position leaves it exactly as read and lets nobody new act on it, and no permit
   for it is accepted. Conduct; an owner who does not touch the position between reading and
   withdrawing meets it (the provider's own conduct premise is designed to give it).
7. `CurrenciesBehave`: each currency of the pool behaves, in the transaction's own call
   (`ownCall`), at the call depth a transaction leaves a payment (`payDepth`). The token, for a
   token; for ether, virtually certain and, for a recipient that is a plain account as read at the
   block's end (`PlainRecipient`), read and conduct.
8. `MinimaMet`: where the removal starts, the principal meets the request's minima. Chosen,
   against the market.
9. `CertainThroughout`: no call reaches the position manager from the zero address
   (`NoCallFromZeroThroughout`), and the hash premise, for the position as read
   (`SlotsApartAsRead`). Virtually certain.
10. `CallersApartThroughout`: the hash premise for whoever calls the position manager over the
   span. Virtually certain.
11. `Withdrawn`: the withdrawal is made.

So it succeeds unless: a call reaches the position manager from the zero address; an account that
may act on the position changes it or lets anybody new act on it, first or inside the withdrawal, or
a permit for it is accepted; a token breaks the rules, does
not pay out, or exists in such quantity that the manager holds `2^127` of it; the recipient of
ether has code that refuses it, or delegates to code before the withdrawal lands; the transaction
carries less gas than the figure `gasFigure`; the principal where the removal starts is below a
minimum; two hashes land within 8 slots of each other; or the
chain has moved to a fork not on the list.

Left out from the start: pools whose hook can refuse a removal; senders who are approved for the
position but do not own it.

What is owed is computed at the pool's price when the removal starts. Trades that land before the
withdrawal change how the payment is split; minima bound only the principal, which the position
manager checks net of fees.

**Statement only.** `gasFigure` is a parameter; the withdrawal is to be proved at `Lp.walkFigure`
(`Headline/GasFigure.lean`). -/
def v4_withdraws_headline (gasFigure : Lp.GasFigure) : Prop :=
  ∀ -- The chain so far, with whatever blocks come before the one the withdrawal lands in.
    (hist : History)
    -- Three blocks of it: the two at whose ends the manager and the position manager are read
    -- fresh, and the one at whose end the provider reads the position (the latest she has seen).
    (freshAt posmFreshAt readAt : Nat)
    -- What she read of the position there, and what she asks for.
    (held : Holding) (ask : Ask)
    -- The block the withdrawal lands in, as far as it has run when the withdrawal's turn comes.
    (landing : BlockInProgress hist)
    -- The fees and gas limit she picks for her transaction, and her signature of it.
    (choice : Lp.TxChoice) (sig : Lp.Signature),
    -- Every block so far ran under a fork the manager has run under since it was deployed
    -- (Cancun through BPO2).
    UnderManagerForks hist →
    -- What she read at block ends: each contract fresh at the end of a block (`freshAt`,
    -- `posmFreshAt`, neither later than `readAt`), and, at the end of block `readAt`, the position
    -- as `held` says, holding liquidity, in a pool the statement covers.
    ReadAtBlockEnds hist freshAt posmFreshAt readAt held →
    -- And, if the position has a subscriber, its subscriber's address as recorded there.
    SubscriberSetAtBlockEnd hist readAt held →
    -- What she picks and signs is in order for `landing`: an amount up to the liquidity read, a
    -- recipient that fits, a deadline not past in `landing`; she signs it as the owner; the
    -- owner's account can pay for it there; and its gas covers `gasFigure`.
    Lp.SendsWith gasFigure landing held ask choice sig →
    -- The execution of the transaction's call: everything it did, from start to finish.
    ∃ execution, IsRun landing (Lp.withdrawalTx landing held ask choice sig) execution ∧
      -- For any rule books for the pool's two currencies:
      ∀ books : RuleBooks,
        -- Whoever may act on the position keeps it as read and lets nobody new act on it, and no
        -- permit for it is accepted, before the withdrawal or inside it.
        KeptAsReadThroughout hist readAt landing execution held →
        -- Each of the pool's currencies behaves in the transaction's own call, by the books.
        CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
          (PlainRecipient hist readAt landing ask.recipient) →
        -- Where the removal starts, the principal meets the request's minima.
        MinimaMet held ask (attempt execution) →
        -- No call from the zero address, and the hash premise for the position as read.
        CertainThroughout hist readAt landing execution held →
        -- And the hash premise for whoever calls the position manager over the span.
        CallersApartThroughout hist readAt landing execution held →
        -- Then the withdrawal is made: she is paid what she is owed, and the position is reduced.
        Withdrawn books held ask landing (Lp.withdrawalTx landing held ask choice sig) execution

end Blanc.V4.Headline

/-! ## The machine check of the surface -/

#assert_surface_clean Blanc.V4.Headline.v4_withdraws_headline
#assurance_surface Blanc.V4.Headline.v4_withdraws_headline
