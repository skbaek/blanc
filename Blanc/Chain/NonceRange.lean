import Blanc.Chain.NonceBody
import Blanc.Chain.NonceCodeless
import Blanc.Chain.HistoryInProgress
import Blanc.Chain.RootDeletion

/-! The nonce and the callers of a plain account across recorded body operations and blocks. -/

namespace Blanc.Chain

open Jaune CallView

/-- A body root entered with the original plain account and a different caller has no frame
whose caller is that account. The record fixes both the root message and its empty deletion set. -/
private theorem body_root_plain_caller_ne {block : BlockContext} {q : Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {root : TopLevel.Execution}
    {a : Address} {n : UInt64} (legacy : block.rules.stateGas = none)
    (hpre : ¬ block.rules.isPrecompile a) (hn : n ≠ 0)
    (hrun : Body.runRecorded block q ops = .ok res) (hr : root ∈ res.executions)
    (hcp : KeptAs a n ByteArray.empty root.frame.checkpoint.world.state)
    (hroot : KeptAs a n ByteArray.empty root.running.state.world.state)
    (hcaller : root.running.context.caller ≠ a) :
    ∀ v ∈ root.run.visits, v.frameStart = true → v.node.start.context.caller ≠ a := by
  obtain ⟨rec, hrec, hentry⟩ := List.mem_filterMap.mp hr
  obtain ⟨_, _, _, hstep⟩ := body_run_records hrun rec hrec
  obtain ⟨input, run, htop, hrootRun, hb⟩ := stepRun_root_with_block hstep hentry
  obtain ⟨⟨_, hp⟩, he⟩ := topLevel_root_prepared htop hrootRun
  have hinput : input.message.context.block.rules.stateGas = none := by rw [hb]; exact legacy
  have hblock : root.running.context.block = block := by
    rw [(Frame.enterWith_run he).2.1, prepare_checkpoint_block hinput hp, hb]
  exact fun v hv hfs => root_plain_caller_ne (by rw [hblock]; exact legacy)
    (by rw [hblock]; exact hpre) hn hroot (PlaceCarry.op_root_fresh legacy hstep hentry a) hcaller
    (stepRun_root_plain_code legacy hstep hentry hn hcp) hv hfs

/-- A recorded body advances the nonce or keeps the account plain and excludes it as
caller of every entered frame, including frames whose effects were reverted. -/
theorem body_nonceAdvancesOrPlain_roots {block : BlockContext} {q : Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult} {a : Address} {n : UInt64}
    (legacy : block.rules.stateGas = none)
    (honly : block.rules.settlement.selfdestructOnlyCreated = true)
    (hpre : ¬ block.rules.isPrecompile a) (hsys : systemAddress ≠ a)
    (hn : n ≠ 0) (h : KeptAs a n ByteArray.empty q.state)
    (hrun : Body.runRecorded block q ops = .ok res) :
    n < (res.final.state.get a).nonce ∨
      (KeptAs a n ByteArray.empty res.final.state ∧ ∀ root ∈ res.executions,
        ∀ v ∈ root.run.visits, v.frameStart = true → v.node.start.context.caller ≠ a) := by
  rcases body_nonceAdvancesOrPlain legacy honly hpre hsys hn h hrun with inc | ⟨plain, -, roots⟩
  · exact .inl inc
  · refine .inr ⟨plain, fun root hr => ?_⟩
    obtain ⟨hcp, hroot, hcaller⟩ := roots root hr
    exact body_root_plain_caller_ne legacy hpre hn hrun hr hcp hroot hcaller

private theorem blockRun_recorded {cfg : ChainConfig} (r : Block.Run cfg) :
    let block := initBlockContext r.fork r.parent r.block.header
    Body.runRecorded block (.init r.parent.state)
      (Body.operations block r.body.transactions r.block.ommers r.block.withdrawals) =
        .ok ⟨r.body.operationResults, r.body.final⟩ := by
  dsimp only
  have ran := r.run_eq
  unfold Block.runBodyRecorded at ran
  obtain ⟨_, _, ran⟩ := Except.bind_eq_ok ran
  obtain ⟨⟨_, _⟩, hbody, ran⟩ := Except.bind_eq_ok ran
  rw [← Except.ok.inj ran]
  exact hbody

/-- From a plain account at a chosen block end, the history either ends with a strictly higher
nonce or ends with the original nonce and code. In the second case no frame of any later block
has the account as its caller. -/
theorem history_nonceAdvancesOrPlain (hist : History) (covered : hist.ForksSatisfy CodePersistsFork)
    {a : Address} {n : UInt64}
    (hpre : hist.ForksSatisfy fun f => ¬ f.ruleSet.isPrecompile a) (hsys : systemAddress ≠ a)
    {j : Nat} (hj : j < hist.runs.length) (hn : n ≠ 0)
    (initial : KeptAs a n ByteArray.empty hist.runs[j].post.state) :
    n < (hist.now.state.get a).nonce ∨
      (KeptAs a n ByteArray.empty hist.now.state ∧ ∀ k (hk : k < hist.runs.length), j < k →
        ∀ root ∈ hist.runs[k].body.executions,
          ∀ v ∈ root.run.visits, v.frameStart = true → v.node.start.context.caller ≠ a) := by
  have through : ∀ k, j ≤ k → ∀ hk : k < hist.runs.length,
      n < (hist.runs[k].post.state.get a).nonce ∨
        (KeptAs a n ByteArray.empty hist.runs[k].post.state ∧
          ∀ i (hi : i < hist.runs.length), j < i → i ≤ k → ∀ root ∈ hist.runs[i].body.executions,
            ∀ v ∈ root.run.visits, v.frameStart = true → v.node.start.context.caller ≠ a) := by
    intro k ordered
    induction k, ordered using Nat.le_induction with
    | base =>
      exact fun _ => .inr ⟨initial, fun _ _ _ _ => False.elim (by omega)⟩
    | succ k ordered ih =>
      intro hk
      let r := hist.runs[k + 1]
      have member : r ∈ hist.runs := List.getElem_mem hk
      have rules := covered r member
      have boundary := consecutive_block_boundary hist.isHistory k hk
      have ran := blockRun_recorded r
      rcases ih (by omega) with inc | ⟨plain, earlier⟩
      · left
        rw [← r.post_state, UInt64.lt_iff_toNat_lt]
        have hparent : NonceAtLeast a (n.toNat + 1) r.parent.state := by
          rw [← boundary]
          exact UInt64.lt_iff_toNat_lt.mp inc
        exact body_nonce_atLeast (block := initBlockContext r.fork r.parent r.block.header)
          rules.1 rules.2 (Nat.succ_pos _) hparent ran
      · have hparent : KeptAs a n ByteArray.empty r.parent.state := by
          rw [← boundary]
          exact plain
        rcases body_nonceAdvancesOrPlain_roots (block := initBlockContext r.fork r.parent r.block.header)
          rules.1 rules.2 (hpre r member) hsys hn hparent ran with inc | ⟨stillPlain, roots⟩
        · exact .inl (r.post_state ▸ inc)
        · refine .inr ⟨r.post_state ▸ stillPlain, fun i hi afterJ beforeEnd => ?_⟩
          by_cases before : i ≤ k
          · exact earlier i hi afterJ before
          · have last : i = k + 1 := by omega
            subst i
            exact roots
  have terminal := through (hist.runs.length - 1) (by omega) (by omega)
  rw [isHistory_last_post hist.isHistory (by omega)] at terminal
  rcases terminal with inc | ⟨plain, roots⟩
  · exact .inl inc
  · exact .inr ⟨plain, fun k hk afterJ => roots k hk afterJ (by omega)⟩

end Blanc.Chain
