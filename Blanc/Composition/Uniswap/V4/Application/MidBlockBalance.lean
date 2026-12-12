import Blanc.Chain.PlainBalance
import Blanc.Composition.Uniswap.V4.Application.MidBlock

/-!
# The block in progress: a plain account that sends nothing has no less ether

Goal `blanc-uniswap-line-v1`, section 8, flag F5, the balance half. `MidBlock.lean` carries a plain
account's nonce and code from the end of the history to where the block's next transaction starts
(`landing.state`). Here its balance: it is at least what it was where the history ends, for an
account that is plain there (`PlainAtEnd`), sends none of the block's earlier transactions
(`SendsNoneIn`) and signs no delegation among them (`NoDelegationBy`). So the part of `Lp.CanPay`
that asks the owner to afford the fee follows from the owner's balance read at the end of the
history's last block.

The one further premise is that the ether in existence where the history ends is below `2^256`,
so that every credit adds exactly. It is part 2 of the headline's own `EtherFits`; no block-end
proof shows it (it is a sum over every account), and the headline already asks it.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4

/-- **Where the block's next transaction starts, a plain account that sent nothing ahead of it in
the block and signed no delegation there has at least the ether it had where the history ends**,
if the ether in existence there is below `2^256`. -/
theorem landing_balance_ge {hist : History} (landing : BlockInProgress hist) {a : Address}
    (plain : PlainAtEnd hist a) (sendsNone : SendsNoneIn landing a)
    (noDelegation : NoDelegationBy a landing.earlier)
    (fits : totalEther hist.now.state < 2 ^ 256) :
    (hist.now.state.get a).balance.toNat ≤ (landing.state.get a).balance.toNat := by
  obtain ⟨hcode, hn0, notPre, notBeacon, notHistory⟩ := plain
  have hpre : ¬ landing.block.rules.isPrecompile a := notPre _ landing.fork_mem
  have start : KeptAs a (hist.now.state.get a).nonce (hist.now.state.get a).code
      (Jaune.Body.InterimResult.init hist.now.state).state := ⟨rfl, rfl⟩
  have preOps := preExecutionOperations_leavePlain (block := landing.block) notBeacon notHistory
  have txOps := transactionOperations_leavePlain (block := landing.block)
    (txs := landing.earlier) fun tx htx => ⟨sendsNone tx htx, noDelegation tx htx⟩
  have afterPre := body_plainKept landing.codePersists.1 landing.codePersists.2 hpre hn0 hcode
    preOps start landing.preRan
  obtain ⟨b1, t1⟩ := body_balMono landing.codePersists.1 landing.codePersists.2 hpre hn0 hcode
    preOps start fits landing.preRan
  obtain ⟨b2, -⟩ := body_balMono landing.codePersists.1 landing.codePersists.2 hpre hn0 hcode
    txOps afterPre t1 landing.txsRan
  exact Nat.le_trans b1 b2

/-- **The owner can afford the withdrawal's fee where the transaction starts** (part 4 of
`Lp.CanPay`), if it could at the end of block `readAt`, the history's last: its balance there
covers the gas limit at the fee cap. -/
theorem owner_affords_of_read {hist : History} {readAt : Nat} (landing : BlockInProgress hist)
    (last : readAt + 1 = hist.runs.length) (held : Holding) (choice : Lp.TxChoice)
    (plain : PlainAtEnd hist held.owner) (sendsNone : SendsNoneIn landing held.owner)
    (noDelegation : NoDelegationBy held.owner landing.earlier)
    (fits : totalEther hist.now.state < 2 ^ 256)
    (affords : choice.gasLimit * choice.maxFee ≤
      ((hist.runs[readAt]'(by omega)).post.state.get held.owner).balance.toNat) :
    choice.gasLimit * choice.maxFee ≤ (landing.state.get held.owner).balance.toNat := by
  rw [← now_eq_blockEnd last] at affords
  exact Nat.le_trans affords (landing_balance_ge landing plain sendsNone noDelegation fits)

/-- The same, with the bound on the ether in existence taken from the headline's `EtherFits`. -/
theorem owner_affords_of_read_fits {hist : History} {readAt freshAt : Nat}
    (landing : BlockInProgress hist) (last : readAt + 1 = hist.runs.length) (held : Holding)
    (choice : Lp.TxChoice) (plain : PlainAtEnd hist held.owner)
    (sendsNone : SendsNoneIn landing held.owner)
    (noDelegation : NoDelegationBy held.owner landing.earlier)
    (fits : EtherFits hist freshAt landing)
    (affords : choice.gasLimit * choice.maxFee ≤
      ((hist.runs[readAt]'(by omega)).post.state.get held.owner).balance.toNat) :
    choice.gasLimit * choice.maxFee ≤ (landing.state.get held.owner).balance.toNat :=
  owner_affords_of_read landing last held choice plain sendsNone noDelegation fits.2.1 affords

/-- **`Lp.CanPay` from reads at the end of the history's last block**: the owner is plain there,
its balance there covers the fee, and its nonce there is below the largest; with the owner sending
nothing ahead of the transaction in its block and signing no delegation there, the owner parts of
`Lp.CanPay` (its balance, code and nonce where the transaction starts) follow. The other parts are
about the transaction's own fields and the block, and are taken as they are. -/
theorem canPay_of_read {hist : History} {readAt : Nat} (landing : BlockInProgress hist)
    (last : readAt + 1 = hist.runs.length) (held : Holding) (ask : Ask) (choice : Lp.TxChoice)
    (sig : Lp.Signature)
    (plain : PlainAtEnd hist held.owner) (sendsNone : SendsNoneIn landing held.owner)
    (noDelegation : NoDelegationBy held.owner landing.earlier)
    (fits : totalEther hist.now.state < 2 ^ 256)
    (fees : choice.maxPriorityFee ≤ choice.maxFee ∧ landing.block.baseFeePerGas ≤ choice.maxFee)
    (room : choice.gasLimit ≤ landing.block.gasLimit - landing.txs.final.executionGasUsed)
    (cap : ∀ c, landing.block.rules.tx.maxGas = some c → choice.gasLimit ≤ c)
    (affords : choice.gasLimit * choice.maxFee ≤
      ((hist.runs[readAt]'(by omega)).post.state.get held.owner).balance.toNat)
    (belowMax : ((hist.runs[readAt]'(by omega)).post.state.get held.owner).nonce ≠ UInt64.max)
    (intrinsic : max (Lp.withdrawalIntrinsic landing held ask choice sig).1
      (Lp.withdrawalIntrinsic landing held ask choice sig).2 ≤ choice.gasLimit) :
    Lp.CanPay landing held ask choice sig := by
  rw [← now_eq_blockEnd last] at belowMax
  exact ⟨fees, room, cap,
    owner_affords_of_read landing last held choice plain sendsNone noDelegation fits affords,
    .inl (owner_code_isEmpty landing plain sendsNone noDelegation),
    owner_nonce_ne_max landing plain sendsNone noDelegation belowMax, intrinsic⟩

end Blanc.V4.Headline
