import Blanc.Composition.Uniswap.V4.Headline.Withdrawal
import Blanc.Chain.PlainPersists
import Blanc.Chain.PlainHistory
import Blanc.Uniswap.V4.Proof.Solvency

/-!
# A plain recipient takes every payment of ether

Goal `blanc-uniswap-line-v1`. If the recipient of ether is a plain account (no code, a nonzero
nonce, not a precompile) where the transaction's own call starts, under a fork without state gas,
then every payment of ether the manager's code sends it in what that call tried returns at once,
with all its gas and the manager's books untouched (`etherPaysOut_of_plain_entry`): its value moves
without fault and its empty code stops at once (`tried_codeless_returns`).

A recipient plain at the end of a block and plain as `PlainRecipient` reads it is plain there: no
block after, none of the landing block's system calls and earlier transactions, and not the
withdrawal itself gives it code or takes its nonce (`history_nonce`, `body_nonce`,
`prepared_call_nonce`), so it takes every payment of ether (`etherPaysOut_of_plainRecipient`), and
the headline's `CurrenciesBehave` gives the join's ether premise (`etherPays_of_behave`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView

/-- A call among the calls the two contracts made is listed, with its world after, in everything
that happened. -/
theorem mem_everywhere_of_ownCalls :
    ∀ (items : List Item) {made : Call} {inside : List Item} {after : World},
      Item.call made inside after ∈ ownCalls items → Item.call made inside after ∈ everywhere items
  | [], _, _, _, hm => by
    rw [ownCalls] at hm
    cases hm
  | .step _ :: rest, _, _, _, hm => by
    rw [ownCalls] at hm
    rw [everywhere]
    exact List.mem_cons_of_mem _ (mem_everywhere_of_ownCalls rest hm)
  | .call m i a :: rest, _, _, _, hm => by
    rw [ownCalls] at hm
    rw [everywhere]
    rcases List.mem_cons.mp hm with h | hm
    · rw [h]
      exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ ?_
      rcases List.mem_append.mp hm with hm | hm
      · split at hm
        · exact List.mem_append_left _ (mem_everywhere_of_ownCalls i hm)
        · cases hm
      · exact List.mem_append_right _ (mem_everywhere_of_ownCalls rest hm)

/-- **A plain recipient takes every payment of ether**, given where the transaction's own call
starts: there the recipient `r` has no code and a nonzero nonce, the fork has no state gas, `r` is
not one of its precompiles, and `r` is not the manager. Each payment of ether to `r` the manager's
code sends in what the call tried returns at once with all its gas, the books untouched. -/
theorem etherPaysOut_of_plain_entry {execution : TopLevel.Execution} {r : Address} {gas depth : Nat}
    (legacy : execution.running.context.block.rules.stateGas = none)
    (hpre : ¬ execution.running.context.block.rules.isPrecompile r)
    (hn : (execution.running.state.world.state.get r).nonce ≠ 0)
    (hc : (execution.running.state.world.state.get r).code.size = 0) (hmgr : r ≠ manager) :
    EtherPaysOut r gas depth (attempt execution) := by
  intro c hc' amount hcall _ _ _
  obtain ⟨⟨ctx, hcaller, hrec, -, hk⟩, ⟨htarget, -⟩, -, -⟩ := hcall
  -- The call is listed among what the transaction's own call tried.
  have listed : ∃ inside', Item.call c.call inside' c.after ∈ everywhere (tried execution.run) := by
    rw [contractCalls_eq, callsAmong] at hc'
    obtain ⟨item, hitem, hsome⟩ := List.mem_filterMap.mp hc'
    cases item with
    | step => cases hsome
    | call m i a =>
      cases hsome
      have h := mem_everywhere_of_ownCalls _ hitem
      rw [attempt, CallMade.attempt, everywhere] at h
      rcases List.mem_cons.mp h with h | h
      · cases h
        cases hcaller
      · rw [everywhere, List.append_nil] at h
        exact mem_everywhere_keeping _ _ h
  obtain ⟨inside', hm⟩ := listed
  obtain ⟨meters, sub, tr, hres⟩ := tried_codeless_returns execution.run legacy hpre hn rfl hc
    c.call inside' c.after hm ⟨ctx, hcaller, hrec ▸ hmgr.symm⟩ hk htarget
  exact ⟨[], c.call.start, ⟨⟨_, _, _, _, hres, Nat.le_add_right _ _⟩, fun _ _ => rfl⟩⟩

/-- A fee-market transaction carries no authorization, so none recovering to any account. -/
theorem noAuthorizationBy_of_feeMarket {tx : Jaune.Transaction} (fee : Lp.FeeMarket tx) (a : Address) :
    NoAuthorizationBy a tx.authorizationList := by
  have hnil : tx.authorizationList = [] := by
    unfold Lp.FeeMarket at fee
    unfold Transaction.authorizationList
    split
    · next h =>
      rw [h] at fee
      exact fee.elim
    · rfl
  rw [hnil]
  exact fun _ h => nomatch h

/-- The manager's forks are forks code persists under. -/
theorem codePersistsFork_of_managerForks {f : Fork} (hf : f ∈ managerForks) : CodePersistsFork f :=
  codePersistsFork_of_mem hf

/-- **A plain recipient, as read at a block's end, takes every payment of ether the withdrawal's
call sends it.** The recipient `r` is plain at the end of block `readAt` and stays so
(`PlainRecipient`): no code, a nonzero nonce, no precompile under the manager's forks, and no
delegation signed by it in a later block or ahead of the withdrawal in its block. Every block of the
history and the landing block are under the manager's forks (`UnderManagerForks`,
`landing.fork_mem`), so none creates, deletes or gives code to an account with a nonzero nonce
except by its own delegation (`history_nonce`, `body_nonce`); the withdrawal is a fee-market
transaction, so it carries no delegation (`SendsAs`), and `execution` is its call (`IsRunAs`).
So `r` is plain where the call starts, and it is not the manager, which holds its code where the
transaction starts (`managerInPlace`). Then `etherPaysOut_of_plain_entry`. -/
theorem etherPaysOut_of_plainRecipient {gasFigure : Lp.GasFigure} {hist : History} {readAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {r : Address} {gas depth : Nat}
    (forks : UnderManagerForks hist) (plain : PlainRecipient hist readAt landing r)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (managerInPlace : landing.state.getCode manager = managerCode) :
    EtherPaysOut r gas depth (attempt execution) := by
  obtain ⟨⟨inHist, hcode0, hnonce0⟩, notPre, later, earlier⟩ := plain
  obtain ⟨-, -, admits, -, -, fee, -, -⟩ := sends
  obtain ⟨prep, f, ⟨hprep, refund, htop⟩, hex⟩ := run
  have hcov : hist.ForksSatisfy CodePersistsFork :=
    fun blk hblk => codePersistsFork_of_managerForks (forks blk hblk)
  have hblock := codePersistsFork_of_managerForks landing.fork_mem
  have hc : NonceCode r (hist.runs[readAt].post.state.getCode r) hist.runs[readAt].post.state :=
    ⟨hnonce0, rfl⟩
  have hnow := history_nonce hist hcov readAt inHist later hc
  have hpre := body_nonce hblock.1 hblock.2 (preExecutionOperations_noAuth r landing.block) hnow
    landing.preRan
  have hland := body_nonce hblock.1 hblock.2 (transactionOperations_noAuth earlier) hpre
    landing.txsRan
  have key := prepared_call_nonce hblock.1 hland (transaction_admitted_sender_nonce admits)
    (noAuthorizationBy_of_feeMarket fee r) hprep htop hex
  have hmgr : r ≠ manager := by
    rintro rfl
    apply Proof.managerCode_size_ne
    have h2 : landing.state.getCode manager = hist.runs[readAt].post.state.getCode manager := hland.2
    rw [← managerInPlace, h2]
    exact hcode0
  obtain ⟨hin, -, hb, -, -⟩ :=
    transaction_prepare_nonce hland (transaction_admitted_sender_nonce admits) hprep
  have hfb : f.message.context.block = landing.block :=
    (prepare_checkpoint_block (by rw [hb]; exact hblock.1) htop).trans hb
  obtain ⟨running, hentry, rfl⟩ := Frame.topLevelExecution?_eq_some hex
  have hctx : running.context.block = landing.block := by
    rw [(Frame.enterWith_run hentry).2.1]
    exact hfb
  have legacy : running.context.block.rules.stateGas = none := by
    rw [hctx]
    exact hblock.1
  have hnp : ¬ running.context.block.rules.isPrecompile r := by
    rw [hctx]
    exact notPre _ landing.fork_mem
  have hcz : (running.state.world.state.get r).code.size = 0 := by
    have k2 : running.state.world.state.getCode r = hist.runs[readAt].post.state.getCode r := key.2
    change (running.state.world.state.getCode r).size = 0
    rw [k2]
    exact hcode0
  exact etherPaysOut_of_plain_entry (execution := TopLevel.Execution.ofEntry f running hentry)
    legacy hnp key.1 hcz hmgr

/-- **The ether premise of the join, from the headline's `CurrenciesBehave`**: when currency 0 is
ether, its `EtherBehaves` gives a plain recipient or `EtherPaysOut`; a plain recipient gives
`EtherPaysOut` (`etherPaysOut_of_plainRecipient`). -/
theorem etherPays_of_behave {gasFigure : Lp.GasFigure} {hist : History} {freshAt readAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {held : Holding} {ask : Ask} {execution : TopLevel.Execution} {books : RuleBooks}
    (forks : UnderManagerForks hist)
    (sends : SendsAs gasFigure landing tx admitted held ask)
    (run : IsRunAs landing tx admitted execution)
    (managerInPlace : landing.state.getCode manager = managerCode)
    (behave : CurrenciesBehave books hist freshAt landing (ownCall execution) held ask payDepth
      (PlainRecipient hist readAt landing ask.recipient)) :
    held.pool.currency0 = 0 →
      EtherPaysOut ask.recipient (ask.gas.forSide .token0) payDepth (attempt execution) := by
  intro h0
  have hb := behave .token0
  split at hb
  · rcases hb.2 with plain | pays
    · exact etherPaysOut_of_plainRecipient forks plain sends run managerInPlace
    · exact pays
  · exact absurd h0 ‹_›

end Blanc.V4.Headline
