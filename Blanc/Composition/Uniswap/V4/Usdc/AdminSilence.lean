import Blanc.Chain.NonceRange
import Blanc.Composition.Uniswap.V4.Headline.TokenTheorems
import Blanc.Composition.Uniswap.V4.Proof.AttemptMembership

/-! The unchanged nonce in `UsdcAdminSilent` excludes the admin as a frame caller
from the reading's block end through the entire next transaction. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4.Headline

private theorem admin_not_precompile :
    ∀ f ∈ managerForks, ¬ f.ruleSet.isPrecompile usdcAdmin := by
  decide +kernel

private theorem system_ne_admin : systemAddress ≠ usdcAdmin := by decide +kernel

/-- A nonce bound at the root and at all nested call starts applies to the call named by
`TriedInNext`, including when that call did not enter code. -/
private theorem nonce_at_tried_call {execution : TopLevel.Execution} {c : CallTried}
    {a : Address} {n : Nat} (member : c ∈ callsTried [] [allTried execution])
    (root : NonceAtLeast a n execution.running.state.world.state)
    (nested : ∀ made inside after, Item.call made inside after ∈ everywhere (tried execution.run) →
      NonceAtLeast a n made.start.state) :
    NonceAtLeast a n c.made.call.start.state := by
  have seen := Proof.mem_everywhere_of_callsTried [] [allTried execution] member
  simp only [allTried, topCall, everywhere, List.append_nil, List.mem_cons] at seen
  rcases seen with own | inner
  · obtain ⟨eq, -, -⟩ := Item.call.inj own
    rw [eq]
    exact root
  · exact nested _ _ _ inner

/-- For a completed history, the admin either advanced its nonce or was
absent as a caller throughout the recorded blocks after the reading. -/
theorem usdc_admin_history {hist : History} {freshAt : Nat} {n : UInt64}
    (forks : UnderManagerForks hist) (freshIn : freshAt < hist.runs.length)
    (nonzero : n ≠ 0)
    (initial : KeptAs usdcAdmin n ByteArray.empty hist.runs[freshAt].post.state) :
    n < (hist.now.state.get usdcAdmin).nonce ∨
      (KeptAs usdcAdmin n ByteArray.empty hist.now.state ∧
        ∀ k (hk : k < hist.runs.length), freshAt < k → ∀ root ∈ hist.runs[k].body.executions,
          ∀ v ∈ root.run.visits, v.frameStart = true → v.node.start.context.caller ≠ usdcAdmin) :=
  history_nonceAdvancesOrPlain hist (fun r hr => codePersistsFork_of_mem (forks r hr))
    (fun r hr => admin_not_precompile _ (forks r hr)) system_ne_admin freshIn nonzero initial

/-- From the block end named by `UsdcAdminSilent`, no frame called by the admin starts
in any later recorded block, in the block in progress so far, or anywhere in the
next transaction that tried `c`. -/
theorem usdc_admin_silent_callers {hist : History} {freshAt : Nat}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {c : CallTried}
    (forks : UnderManagerForks hist) (triedOutside : TriedOutside usdc landing tx admitted execution c)
    (silent : UsdcAdminSilent hist freshAt c) :
    (∀ k (hk : k < hist.runs.length), freshAt < k → ∀ root ∈ hist.runs[k].body.executions,
      ∀ v ∈ root.run.visits, v.frameStart = true → v.node.start.context.caller ≠ usdcAdmin) ∧
    (∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      ∀ v ∈ root.run.visits, v.frameStart = true → v.node.start.context.caller ≠ usdcAdmin) ∧
    (∀ v ∈ execution.run.visits, v.frameStart = true → v.node.start.context.caller ≠ usdcAdmin) := by
  obtain ⟨⟨freshIn, empty, nonzero⟩, ⟨_, sameNonce⟩⟩ := silent
  let n := (hist.runs[freshAt].post.state.get usdcAdmin).nonce
  have initial : KeptAs usdcAdmin n ByteArray.empty hist.runs[freshAt].post.state :=
    ⟨rfl, ByteArray.size_eq_zero_iff.mp empty⟩
  have noIncrease : ¬ NonceAtLeast usdcAdmin (n.toNat + 1) c.made.call.start.state := by
    intro increased
    unfold NonceAtLeast at increased
    rw [sameNonce] at increased
    exact Nat.not_succ_le_self _ increased
  obtain ⟨admits, ⟨prep, f, ⟨hprep, refund, htop⟩, hex⟩, member⟩ := triedOutside.1
  rw [← callsTried_allTried] at member
  have hmax := transaction_admitted_sender_nonce admits
  have rules := codePersistsFork_of_mem landing.fork_mem
  have notPre := admin_not_precompile _ landing.fork_mem
  have nextBound (bound : NonceAtLeast usdcAdmin (n.toNat + 1) landing.state) :
      NonceAtLeast usdcAdmin (n.toNat + 1) c.made.call.start.state := by
    obtain ⟨root, nested⟩ :=
      prepared_call_starts_transaction_nonce_atLeast rules.1 (Nat.succ_pos _) bound hmax hprep htop hex
    exact nonce_at_tried_call member root nested
  have soFar := runRecorded_joined landing.preRan landing.txsRan
  rcases usdc_admin_history forks freshIn nonzero initial with
      advanced | ⟨historyPlain, historyRoots⟩
  · have bound := body_nonce_atLeast rules.1 rules.2 (Nat.succ_pos _)
      (UInt64.lt_iff_toNat_lt.mp advanced) soFar
    exact (noIncrease (nextBound bound)).elim
  rcases body_nonceAdvancesOrPlain_roots rules.1 rules.2 notPre system_ne_admin nonzero historyPlain
      soFar with advanced | ⟨landingPlain, landingRoots⟩
  · exact (noIncrease (nextBound (UInt64.lt_iff_toNat_lt.mp advanced))).elim
  rcases prepared_call_starts_transaction_nonceAdvancesOrPlain rules.1 notPre nonzero landingPlain
      hmax hprep htop hex with ⟨root, nested⟩ | ⟨rootPlain, -, caller, checkpointPlain, -⟩
  · exact (noIncrease (nonce_at_tried_call member root nested)).elim
  refine ⟨historyRoots, ?_, ?_⟩
  · rw [← executions_joined]
    exact landingRoots
  obtain ⟨_, hb, hcode, hinit⟩ := transaction_prepare_start hprep
  have legacy : prep.input.message.context.block.rules.stateGas = none := by rw [hb]; exact rules.1
  have frameBlock := (prepare_checkpoint_block legacy htop).trans hb
  obtain ⟨running, entered, rfl⟩ := Frame.topLevelExecution?_eq_some hex
  have context := (Frame.enterWith_run entered).2.1
  have rootBlock := (congrArg CallContext.block context).trans frameBlock
  have fresh : usdcAdmin ∉ running.state.selfDestructs := by
    change usdcAdmin ∉ running.state.substate.selfDestructs
    rw [enterWith_selfDestructs entered]
    change usdcAdmin ∉ f.checkpoint.selfDestructs
    rw [prepare_deletions_noStateGas legacy htop]
    exact hinit _
  have ownCode : running.context.recipient = usdcAdmin → running.context.code.size = 0 := by
    rw [context]
    intro recipient
    have positive : (f.checkpoint.world.state.get usdcAdmin).nonce ≠ 0 := by
      rw [checkpointPlain.1]
      exact nonzero
    have kind := (prepared_dep_of_nonce positive htop).resolve_right (fun ne => ne recipient)
    exact prepare_call_code_of_plain_checkpoint legacy hcode htop (by rw [checkpointPlain.2]; rfl)
      kind recipient
  have rootLegacy : running.context.block.rules.stateGas = none := by rw [rootBlock]; exact rules.1
  have rootNotPre : ¬ running.context.block.rules.isPrecompile usdcAdmin := by
    rw [rootBlock]
    exact notPre
  exact fun v hv hfs =>
    root_plain_caller_ne rootLegacy rootNotPre nonzero rootPlain fresh caller ownCode hv hfs

end Blanc.V4.Usdc
