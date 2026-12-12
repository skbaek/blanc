import Blanc.Chain.PlainKept
import Blanc.Composition.Uniswap.V4.Application.SystemCalls
import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalTx

/-!
# The block in progress: a plain account that sends nothing keeps its nonce and code

Goal `blanc-uniswap-line-v1`, section 8 ("One application"), flag F5. Merkle proofs exist only at
a block's end; the withdrawal's premises read the owner's nonce, code and balance where the
block's next transaction starts (`landing.state`), and USDC's admin's nonce where a call inside
that transaction starts. This file bridges the nonce and code from the end of the history's last
block to both places, for a **plain account** (no code, a nonzero nonce, not a precompile and
neither system contract) that

* sends none of the block's earlier transactions (`SendsNoneIn`: no earlier transaction's
  signature recovers to it), and
* signs no delegation among them (`NoDelegationBy`, the headline's own vocabulary).

How a reader settles these: the account at the end of the last block of the history (an account
proof), the address (not a precompile, not a system contract: decided), and the block's earlier
transactions (sender recovery and authority recovery of each).

The balance half ("not lower") is not here. Nothing in `Blanc/Chain` yet bounds an account's
balance from below across a run of other accounts' code, with its reverts and nested calls.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- **The account sends none of the block's earlier transactions**: no earlier transaction's
signature recovers to it under the block's chain id. How it is settled: read, by recovering the
sender of each transaction ahead of the withdrawal in its block. -/
def SendsNoneIn {hist : History} (landing : BlockInProgress hist) (a : Address) : Prop :=
  ∀ tx ∈ landing.earlier, recoverSender landing.block.chainId tx ≠ .ok a

/-- **A plain account where the history ends**, apart from the protocol's own accounts: no code,
a nonzero nonce, not a precompile under any of the manager's forks, and neither system contract
(EIP-4788's beacon roots, EIP-2935's history storage). -/
def PlainAtEnd (hist : History) (a : Address) : Prop :=
  (hist.now.state.getCode a).size = 0 ∧ (hist.now.state.get a).nonce ≠ 0 ∧
    (∀ f ∈ managerForks, a ∉ f.ruleSet.precompiles) ∧ a ≠ beaconRootsAddress ∧
    a ≠ historyStorageAddress

/-- **Where the block's next transaction starts, a plain account that sent nothing ahead of it
in the block and signed no delegation there has the nonce and the code it had where the history
ends.** -/
theorem landing_plainKept {hist : History} (landing : BlockInProgress hist) {a : Address}
    (plain : PlainAtEnd hist a) (sendsNone : SendsNoneIn landing a)
    (noDelegation : NoDelegationBy a landing.earlier) :
    (landing.state.get a).nonce = (hist.now.state.get a).nonce ∧
      (landing.state.get a).code = (hist.now.state.get a).code := by
  obtain ⟨hcode, hn0, notPre, notBeacon, notHistory⟩ := plain
  have hpre : ¬ landing.block.rules.isPrecompile a := notPre _ landing.fork_mem
  have start : KeptAs a (hist.now.state.get a).nonce (hist.now.state.get a).code
      (Jaune.Body.InterimResult.init hist.now.state).state := ⟨rfl, rfl⟩
  have afterPre := body_plainKept landing.codePersists.1 landing.codePersists.2 hpre hn0 hcode
    (preExecutionOperations_leavePlain notBeacon notHistory) start landing.preRan
  have afterTxs := body_plainKept landing.codePersists.1 landing.codePersists.2 hpre hn0 hcode
    (transactionOperations_leavePlain fun tx htx => ⟨sendsNone tx htx, noDelegation tx htx⟩)
    afterPre landing.txsRan
  exact afterTxs

/-- **A history whose last block is block `j` ends where block `j` ends.** -/
theorem now_eq_blockEnd {hist : History} {j : Nat} (last : j + 1 = hist.runs.length) :
    hist.now.state = (hist.runs[j]'(by omega)).post.state := by
  have h := isHistory_last_post hist.isHistory (by omega)
  have hj : hist.runs.length - 1 = j := by omega
  simp only [hj] at h
  rw [h]

/-! ## The owner's forms -/

/-- **The withdrawal transaction's nonce is the owner's nonce as read at the end of block
`readAt`**, the history's last block, if the owner sent nothing ahead of it in the landing block
and signed no delegation there. -/
theorem withdrawalTx_nonce_of_read {hist : History} {readAt : Nat} (landing : BlockInProgress hist)
    (last : readAt + 1 = hist.runs.length) (held : Holding) (ask : Ask) (choice : Lp.TxChoice)
    (sig : Lp.Signature) (plain : PlainAtEnd hist held.owner)
    (sendsNone : SendsNoneIn landing held.owner) (noDelegation : NoDelegationBy held.owner landing.earlier) :
    (Lp.withdrawalTx landing held ask choice sig).nonce =
      ((hist.runs[readAt]'(by omega)).post.state.get held.owner).nonce := by
  show (landing.state.get held.owner).nonce = _
  rw [(landing_plainKept landing plain sendsNone noDelegation).1, now_eq_blockEnd last]

/-- **The owner's code where the transaction starts is empty** (part 5 of `Lp.CanPay`, its first
case). -/
theorem owner_code_isEmpty {hist : History} (landing : BlockInProgress hist) {a : Address}
    (plain : PlainAtEnd hist a) (sendsNone : SendsNoneIn landing a)
    (noDelegation : NoDelegationBy a landing.earlier) :
    (landing.state.get a).code.isEmpty = true := by
  rw [(landing_plainKept landing plain sendsNone noDelegation).2]
  have h : (hist.now.state.get a).code.size = 0 := plain.1
  exact beq_iff_eq.mpr h

/-- **The owner's nonce where the transaction starts is below the largest** (part 6 of
`Lp.CanPay`), when it is where the history ends. -/
theorem owner_nonce_ne_max {hist : History} (landing : BlockInProgress hist) {a : Address}
    (plain : PlainAtEnd hist a) (sendsNone : SendsNoneIn landing a)
    (noDelegation : NoDelegationBy a landing.earlier)
    (belowMax : (hist.now.state.get a).nonce ≠ UInt64.max) :
    (landing.state.get a).nonce ≠ UInt64.max := by
  rw [(landing_plainKept landing plain sendsNone noDelegation).1]
  exact belowMax

/-! ## Where a call of the next transaction starts -/

/-- Each call tried in a list of items is listed, at some depth, among them. -/
theorem callsTried_mem : ∀ (done items : List Item) (c : CallTried), c ∈ callsTried done items →
    Item.call c.made.call c.made.inside c.made.after ∈ everywhere items
  | _, [], _, h => by simp only [callsTried, List.not_mem_nil] at h
  | done, .step b :: rest, c, h => by
    rw [callsTried] at h
    rw [everywhere]
    exact List.mem_cons_of_mem _ (callsTried_mem _ rest c h)
  | done, .call made inside after :: rest, c, h => by
    rw [callsTried] at h
    rw [everywhere]
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_cons_self
    · rcases List.mem_append.mp h with h | h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (callsTried_mem _ inside c h))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (callsTried_mem _ rest c h))
termination_by _ items => sizeOf items

/-- **Where a call tried in the block's next transaction starts, a plain account that sent
nothing ahead of it in the block, does not send it, and signed no delegation in the block up to
and including it, has the nonce it had where the history ends.** -/
theorem tried_start_nonce {hist : History} (landing : BlockInProgress hist) {a : Address}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {c : CallTried} (plain : PlainAtEnd hist a) (sendsNone : SendsNoneIn landing a)
    (noDelegation : NoDelegationBy a landing.earlier)
    (notSender : recoverSender landing.block.chainId tx ≠ .ok a)
    (noDelegationHere : NoDelegationBy a [tx])
    (tried : TriedInNext landing tx admitted execution c) :
    (c.made.call.start.state.get a).nonce = (hist.now.state.get a).nonce := by
  obtain ⟨admittedNext, ⟨prep, f, ⟨hprep, refund, htop⟩, hex⟩, member⟩ := tried
  rw [← callsTried_allTried] at member
  obtain ⟨hnonce, hcode⟩ := landing_plainKept landing plain sendsNone noDelegation
  have hpre : ¬ landing.block.rules.isPrecompile a := plain.2.2.1 _ landing.fork_mem
  have hsender : admitted.sender ≠ a := by
    intro he
    apply notSender
    rw [← he]
    exact transaction_admitted_sender admittedNext
  have hc : KeptAs a (hist.now.state.get a).nonce (hist.now.state.get a).code landing.state :=
    ⟨hnonce, hcode⟩
  obtain ⟨atOwn, atInner⟩ := prepared_call_starts_plainKept landing.codePersists.1 hpre plain.2.1
    plain.1 hc hsender (transaction_admitted_sender_nonce admittedNext)
    (noDelegationHere tx List.mem_cons_self) hprep htop hex
  have seen := callsTried_mem [] [allTried execution] c member
  simp only [allTried, topCall, everywhere, List.append_nil, List.mem_cons] at seen
  rcases seen with same | inner
  · rw [Item.call.injEq] at same
    rw [same.1]
    exact atOwn.1
  · exact (atInner _ _ _ inner).1

/-- **USDC's admin's silence where a call of the next transaction starts** (`UsdcAdminSilent`),
from reads at two blocks' ends and the landing block's transactions: the admin is plain at the end
of block `freshAt`; block `readAt` is the history's last; there the admin is plain and its nonce is
the one at `freshAt`; and in the landing block it sends nothing ahead of the transaction, does not
send it, and signs no delegation up to it. -/
theorem usdcAdminSilent_of_reads {hist : History} {freshAt readAt : Nat}
    (landing : BlockInProgress hist) {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (fresh : PlainAtBlockEnd hist freshAt usdcAdmin)
    (last : readAt + 1 = hist.runs.length) (plainRead : PlainAtBlockEnd hist readAt usdcAdmin)
    (sameNonce : ∀ (kIn : freshAt < hist.runs.length) (rIn : readAt < hist.runs.length),
      (hist.runs[readAt].post.state.get usdcAdmin).nonce =
        (hist.runs[freshAt].post.state.get usdcAdmin).nonce)
    (sendsNone : SendsNoneIn landing usdcAdmin)
    (noDelegation : NoDelegationBy usdcAdmin landing.earlier)
    (notSender : recoverSender landing.block.chainId tx ≠ .ok usdcAdmin)
    (noDelegationHere : NoDelegationBy usdcAdmin [tx])
    (tried : TriedInNext landing tx admitted execution c) :
    UsdcAdminSilent hist freshAt c := by
  obtain ⟨rIn, rCode, rNonce⟩ := plainRead
  have hnow := now_eq_blockEnd last
  have plain : PlainAtEnd hist usdcAdmin := by
    refine ⟨by rw [hnow]; exact rCode, by rw [hnow]; exact rNonce, ?_, by decide, by decide⟩
    intro f hf
    unfold managerForks at hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨fresh, fresh.1, ?_⟩
  rw [tried_start_nonce landing plain sendsNone noDelegation notSender noDelegationHere tried, hnow]
  exact sameNonce fresh.1 rIn

end Blanc.V4.Headline
