import Blanc.Uniswap.V4.Proof.ConductGivesKept
import Blanc.Uniswap.V4.Proof.IntegritySpanCarry

/-!
# The one conduct premise gives integrity's over the withdrawal's span

Goal `blanc-uniswap-line-v1`, section 8 ("The chain connects"): `v4_conduct_gives_kept_throughout`
(`Headline/Conduct.lean`). The kept carry of `Proof/ConductGivesKept.lean` (`keptCarry`, rebased at
each call's start) is run over the three stretches `OverWithdrawalSpan` names, all over the span's
run `didSoFar landing ++ [attempt execution]`:

* **The blocks after the reading** (`keptSpanBlocks`): `blockKeptCarry`, by induction from the
  reading, as `v4_conduct_gives_kept_proved` does.
* **The block in progress** (`keptLanding`): the kept carry over each of the block's recorded roots
  (`keptRootStep`, the root's call listed by `didSoFar landing`), joined by `recorded_books`; then
  the transaction's preparation and entry (`transactionStart_books`), which give the invariant where
  the withdrawal's code starts.
* **The insides of the attempt's outside calls** (`outsideCrossK`): the request carry with more
  said of each outside call (`requestCarryX`, `attemptGoodX`), crossing it by the kept carry
  rebased at the call's start (`outsideCarryW`, `keptCarry_frame`), which gives `KeptBy` over what
  the call did.

The signature part of `KeptThroughout` is the one premise's part 3
(`noPermitAccepted_of_ownersSideSendsNothing`) on each stretch.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. The crossing rule, with `KeptBy` inside -/

/-- `KeptBy` over nothing. -/
theorem keptBy_nil (hist : History) (read : World) (t : U256) (run : List Item) :
    KeptBy hist read t run [] :=
  fun _ _ _ member => by
    rw [everywhere] at member
    cases member

/-- **The crossing rule under the conduct premise, with `KeptBy` inside** (`OutsideCrossFX`):
`outsideCrossW`'s conclusion, and every call of what the child did kept relative to its own start,
by the kept carry rebased at the child's start; `Wk` there brings the hash premises back to the
reading's. -/
theorem outsideCrossK {hist : History} {run : List Item} {read : World} {t : U256}
    (rules : PosmFrameRules) (w1 : PosmTokenEntriesName) (w2 : PosmRequestsName)
    (unlockEntry : PosmUnlockEntry) (unlockForwards : PosmUnlockForwards)
    (codeRuns : PosmCodeRunsIn run) (callsBack : ManagerCallsBackToUnlocker run)
    (forwards : ManagerForwardsTo run) (exists_ : Lp.owner read t ≠ 0) (keyFiled : KeyFiled read t)
    (ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run)
    (mgrApart : ManagerSlotsApart hist read t run) :
    OutsideCrossFX hist run read t (OutPremW hist read t run) (KeptBy hist read t run) := by
  intro G made after facts stored ctx start out finished ok listed prem wk
  refine ⟨outsideCrossW rules w1 w2 unlockEntry unlockForwards codeRuns callsBack forwards exists_ keyFiled
    ownerApart mgrApart G made after facts stored ctx start out finished ok listed prem wk, ?_⟩
  obtain ⟨L, carryHyps, frm⟩ := outsideCarryW rules w1 w2 unlockEntry unlockForwards codeRuns callsBack
    forwards exists_ keyFiled ownerApart mgrApart G made after facts stored ctx out finished ok listed prem wk
  obtain ⟨-, seen⟩ := keptCarry_frame carryHyps G frm (integrityInvIn_read hist run G.start.state.world t)
  intro m i a member _ _
  have kept : KeptCall hist G.start.state.world t run m i a := (seen _ member).2.2
  exact ⟨kept.1, fun account apart may => kept.2.1 account ((wk.slotsApart_iff account run).mpr apart) may,
    fun n ni na inner account apart may =>
      kept.2.2 n ni na inner account ((wk.slotsApart_iff account run).mpr apart) may⟩

/-! ## 2. The blocks after the reading -/

/-- **The kept carry over the blocks after the reading**, over any `run`: the invariant at the end
of every block from the reading on, and every call of a block after the reading kept relative to
its own start (`KeptBy`). -/
theorem keptSpanBlocks (hist : History) (run : List Item) (freshAt posmFreshAt readAt : Nat) (t : U256)
    (read : World) (forks : UnderManagerForks hist)
    (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (existing : ExistsAtBlockEnd hist readAt t read)
    (runs : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk))
    (callsBack : ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk))
    (slotsApart : WithdrawalSlotsApart hist read t (Lp.owner read t) run)
    (quiet : ∀ blk ∈ hist.runs.drop (readAt + 1), OwnersSideSendsNothing read t (blockDid blk))
    (noZero : ∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk))
    (callers : ∀ blk ∈ hist.runs.drop (readAt + 1), CallersSlotsApartIn hist read t run (blockDid blk)) :
    (∀ later, readAt ≤ later → ∀ inHist : later < hist.runs.length,
      IntegrityInvIn hist run read t (stateWorld hist.runs[later].post.state)) ∧
      ∀ blk ∈ hist.runs.drop (readAt + 1), KeptBy hist read t run (blockDid blk) := by
  have forwards := managerForwards hist freshAt posmFreshAt readAt forks placed
  have filed : KeyFiled read t := keyFiled_of_poolKey rfl existing.2.2
  obtain ⟨_, readEq⟩ := existing.1
  have step : ∀ (n : Nat) (inHist : n + 1 < hist.runs.length), readAt ≤ n →
      IntegrityInvIn hist run read t (stateWorld (hist.runs[n]'(Nat.lt_of_succ_lt inHist)).post.state) →
      IntegrityInvIn hist run read t (stateWorld hist.runs[n + 1].post.state) ∧
        ∀ x ∈ everywhere (blockDid hist.runs[n + 1]), KSeen hist run read t x := by
    intro n inHist after before
    have member : hist.runs[n + 1] ∈ hist.runs.drop (readAt + 1) :=
      getElem_mem_drop inHist (Nat.succ_le_succ after)
    exact blockKeptCarry posmFrameRules hist run freshAt posmFreshAt readAt t read n inHist forks placed
      existing runs callsBack forwards filed slotsApart after (quiet _ member) (noZero _ member)
      (callers _ member) before
  have all : ∀ later : Nat, readAt ≤ later → ∀ inHist : later < hist.runs.length,
      IntegrityInvIn hist run read t (stateWorld hist.runs[later].post.state) := by
    intro later le
    induction later, le using Nat.le_induction with
    | base =>
      intro inHist
      have atRead : stateWorld (hist.runs[readAt]'inHist).post.state = read := readEq.symm
      rw [atRead]
      exact integrityInvIn_read hist run read t
    | succ n le ih =>
      intro inHist
      exact (step n inHist le (ih (Nat.lt_of_succ_lt inHist))).1
  refine ⟨all, fun blk member => ?_⟩
  obtain ⟨j, inHist, le, rfl⟩ := exists_getElem_of_mem_drop member
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  exact keptBy_of_kSeen (step n inHist (by omega) (all n (by omega) (Nat.lt_of_succ_lt inHist))).2

/-! ## 3. The block in progress -/

/-- **What the block in progress gives the kept span**, over the span's run: both contracts' code
where the withdrawal's transaction lands, the invariant where its call's code starts, and every
call of what the block did so far kept relative to its own start. -/
structure KeptLanding (hist : History) (landing : BlockInProgress hist) (execution : TopLevel.Execution)
    (read : World) (t : U256) : Prop where
  codes : CodesAt landing.state
  atStart : IntegrityInvIn hist (didSoFar landing ++ [attempt execution]) read t
    execution.running.state.world
  kept : KeptBy hist read t (didSoFar landing ++ [attempt execution]) (didSoFar landing)

/-- **The kept carry up to the withdrawal's call**: the blocks after the reading
(`keptSpanBlocks`), then the kept carry over the block in progress's recorded run
(`recorded_books`, `keptRootStep`), then the transaction's preparation and entry
(`transactionStart_books`). -/
theorem keptLanding {gasFigure : Lp.GasFigure} {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {read : World}
    (forks : UnderManagerForks hist) (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (atRead : AtBlockEnd hist readAt read) (sends : SendsAs gasFigure landing tx admitted held ask)
    (isRun : IsRunAs landing tx admitted execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    (∀ blk ∈ hist.runs.drop (readAt + 1),
      KeptBy hist read held.t (didSoFar landing ++ [attempt execution]) (blockDid blk)) ∧
      KeptLanding hist landing execution read held.t := by
  obtain ⟨runs, runsSpan, callsBack, callsBackSpan⟩ := spanCodeFacts forks readEnds sends isRun
  have fwdSpan := managerForwardsInSpan gasFigure hist freshAt posmFreshAt readAt held ask landing tx admitted
    execution forks readEnds sends isRun
  obtain ⟨existing, -, slotsRun⟩ := span_reading forks readEnds atRead apart.1
  obtain ⟨readIn, -⟩ := existing.1
  have filed : KeyFiled read held.t := keyFiled_of_poolKey rfl existing.2.2
  obtain ⟨ends, blocksKept⟩ := keptSpanBlocks hist _ freshAt posmFreshAt readAt held.t read forks readEnds.1
    existing runs callsBack slotsRun quiet.1 noZero.1.1 apart.2.1
  have atNow := ends (hist.runs.length - 1) (by omega) (by omega)
  rw [isHistory_last_post hist.isHistory (by omega)] at atNow
  have within : ∀ x ∈ everywhere (didSoFar landing), x ∈ everywhere (didSoFar landing ++ [attempt execution]) :=
    fun x member => mem_everywhere_append.mpr (.inl member)
  have fork := codePersistsFork_of_mem landing.fork_mem
  have joined := runRecorded_joined landing.preRan landing.txsRan
  have roots := landing_rootsOK landing
  have listedRoot : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      ∀ x ∈ everywhere [executionDid root], x ∈ everywhere (didSoFar landing) :=
    fun root member x seen => mem_everywhere_map_executionDid member seen
  have filedHyps : FiledHyps hist (didSoFar landing ++ [attempt execution]) read held.t (didSoFar landing) :=
    ⟨posmFrameRules, fun made inside after mem => runsSpan made inside after (within _ mem), filed, slotsRun.2,
      fun F listed frame _ apartA => frame.preApart_of_seen apartA (.inr (hashStepsSeen_of_listed listed within))⟩
  have carryHyps : CarryHypsW hist (didSoFar landing ++ [attempt execution]) read held.t (didSoFar landing) :=
    { filedHyps with
      exists_ := existing.2.1
      w1 := posm_token_entries_name
      w2 := posm_requests_name
      unlockEntry := posmUnlockEntry
      unlockForwards := posmUnlockForwards
      conduct := quiet.2.1
      noZero := noZero.1.2
      callers := apart.2.2.1
      callsBack := fun made inside after mem => callsBackSpan made inside after (within _ mem)
      forwards := fun made inside after mem => fwdSpan made inside after (within _ mem)
      managerApart := fun F listed frame finished sized => managerApart_of_hashed slotsRun.1 frame finished
        sized fun b own => List.mem_append_right _
          (ownHashes_mem_hashedBy frame.runsAs (hashStepsSeen_of_listed listed within) b own) }
  obtain ⟨⟨codesLanding, atLanding⟩, keptRoots⟩ := recorded_books fork.1 fork.2
    (fun _ _ same inv => IntegrityInvIn.of_sameBooks same inv) joined
    (fun root member codeP codeM entry notP notM atCheckpoint => by
      rw [executions_joined] at member
      exact keptRootStep carryHyps
        (fun kept => ScopeFrame.ofListedRoot ((roots root member).facts codeM) codeP (listedRoot root member) kept)
        (root_call_listed (listedRoot root member)) codeP codeM entry notP notM atCheckpoint)
    ⟨codesAt_now forks readEnds.1, atNow⟩
  rw [executions_joined] at keptRoots
  obtain ⟨prep, f, ⟨prepares, refund, framed⟩, entered⟩ := isRun
  refine ⟨blocksKept, codesLanding,
    atLanding.of_sameBooks (transactionStart_books fork.1 codesLanding prepares framed entered),
    keptBy_of_kSeen fun x member => ?_⟩
  obtain ⟨root, inRoots, inRoot⟩ := mem_everywhere_executions member
  exact keptRoots root inRoots x inRoot

/-! ## 4. The span -/

/-- **The one conduct premise gives integrity's over the withdrawal's span**, with the admission
`Sends` and `IsRun` share. -/
theorem keptThroughout_of_conduct {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    KeptThroughout hist readAt landing execution read held.t := by
  obtain ⟨blocksKept, landed⟩ := keptLanding forks readEnds atRead sends isRun quiet noZero apart
  obtain ⟨-, runsSpan, -, callsBackSpan⟩ := spanCodeFacts forks readEnds sends isRun
  have fwdSpan := managerForwardsInSpan gasFigure hist freshAt posmFreshAt readAt held ask landing tx admitted
    execution forks readEnds sends isRun
  obtain ⟨existing, -, slotsRun⟩ := span_reading forks readEnds atRead apart.1
  have filed : KeyFiled read held.t := keyFiled_of_poolKey rfl existing.2.2
  let run : List Item := didSoFar landing ++ [attempt execution]
  have core : ReqCore hist run read held.t ask.deadline (removalActions held.pool held.t ask)
      (OutPremW hist read held.t run) :=
    ⟨posmFrameRules, posmRequestSpares, posmUnlockEntry, posmUnlockForwards, posmMulticallDelegates,
      posmCallsSelfOutsideRows, fwdSpan, callsBackSpan, runsSpan, existing.2.1, filed, slotsRun.2,
      removalActions_spare _ _ _,
      outsideCrossW posmFrameRules posm_token_entries_name posm_requests_name posmUnlockEntry
        posmUnlockForwards runsSpan callsBackSpan fwdSpan existing.2.1 filed slotsRun.2 slotsRun.1⟩
  have good := attemptGoodX sends isRun landed.codes core
    (outsideCrossK posmFrameRules posm_token_entries_name posm_requests_name posmUnlockEntry
      posmUnlockForwards runsSpan callsBackSpan fwdSpan existing.2.1 filed slotsRun.2 slotsRun.1)
    (keptBy_nil hist read held.t run) (Wk.of_inv landed.atStart)
    fun c inA out =>
      have callMem : Item.call c.call c.inside c.after ∈ everywhere [attempt execution] :=
        mem_everywhere_of_ownCalls _ (mem_of_callsAmong inA)
      ⟨quiet.2.2 c inA out, apart.2.2.2 c inA out,
        fun m i a mem => noZero.2 m i a (everywhere_inside _ callMem _ mem)⟩
  exact ⟨⟨blocksKept, landed.kept, fun c member out => (good c member out).2⟩,
    ⟨fun blk member => noPermitAccepted_of_ownersSideSendsNothing (quiet.1 blk member),
      noPermitAccepted_of_ownersSideSendsNothing quiet.2.1,
      fun c member out => noPermitAccepted_of_ownersSideSendsNothing (quiet.2.2 c member out)⟩⟩

end Blanc.V4.Proof

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- **The one conduct premise gives the withdrawal's** (`v4_conduct_gives_kept_throughout`):
`Sends` and `IsRun` speak of one admission (`Sends.isRunAs`), and `keptThroughout_of_conduct`
gives the conclusion. -/
theorem v4_conduct_gives_kept_throughout_proved : v4_conduct_gives_kept_throughout := by
  intro gasFigure hist freshAt posmFreshAt readAt held ask landing tx execution read forks readEnds atRead
    sends' isRun' quiet noZero apart
  obtain ⟨_, sends, isRun⟩ := Sends.isRunAs sends' isRun'
  exact keptThroughout_of_conduct forks readEnds atRead sends isRun quiet noZero apart

/-- **The one conduct premise gives the withdrawal statement's conduct premise as it is written**
(`KeptAsReadThroughout`, part 5 of `v4_withdraws_headline`): `v4_conduct_gives_kept_throughout`
for the world at the reading, by `keptAsReadThroughout_of_keptThroughout`. -/
theorem keptAsReadThroughout_of_conduct {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {execution : TopLevel.Execution} {read : World}
    (forks : UnderManagerForks hist) (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (atRead : AtBlockEnd hist readAt read) (sends : Sends gasFigure landing tx held ask)
    (isRun : IsRun landing tx execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    KeptAsReadThroughout hist readAt landing execution held :=
  keptAsReadThroughout_of_keptThroughout atRead
    (v4_conduct_gives_kept_throughout_proved gasFigure hist freshAt posmFreshAt readAt held ask landing tx
      execution read forks readEnds atRead sends isRun quiet noZero apart)

end Blanc.V4.Headline
