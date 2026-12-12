import Blanc.Composition.Uniswap.V4.Proof.ConductGivesUndisturbedThrough
import Blanc.Composition.Uniswap.V4.Proof.ConductGivesKeptThroughout

/-!
# The conduct connector over the block in progress before the withdrawal's transaction

The withdrawal-pays statement (`Headline/WithdrawalPays.lean`) concludes `Undisturbed` over
`momentsThrough`: the moments of the history (`momentsOnPool`), then the pool's operations in what
the block in progress did before the transaction (`didSoFar landing`), then those in what the
transaction's call did and kept. `conduct_gives_undisturbed_through` covers the first part. This
file covers the second, under the premises `keptLanding` takes.

* **The salt carry over one root** (`saltRootStep`): as `keptRootStep` runs the kept carry, for a
  root whose frame is one of the scope and whose call is listed.
* **The salt carry over the block in progress** (`saltLanding`): the salt carry over each of the
  block's recorded roots (`saltRootStep`), joined by `recorded_books`, from the invariant at the
  end of the last recorded block (`keptSpanBlocks`), as `keptLanding` runs the kept carry.
* **No liquidity call on the position among calls the salt carry observed**
  (`not_liquidityCall_of_noSalt`), and so none among the operations on any pool in what the block
  in progress did (`undisturbed_didSoFar`).
* **The blocks after the reading, over the span's run** (`undisturbed_blocks_span`): as
  `v4_conduct_gives_undisturbed_proved`, with the span's run and the landing premises.
* **Joined** (`undisturbed_landing`, `undisturbed_through_landing`): `Undisturbed` over the
  moments of the history and the block in progress's operations, from the end of block `readAt`,
  for every count within that list; and the same read in `momentsThrough`.

What remains for `PaidFromReading`'s part 2 is the part in the transaction's own call, before the
removal.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. The salt carry over one root -/

/-- **The salt carry over one root**: as `keptRootStep`; a kept root's frame is one the carry
admits, its sender being neither contract, given that it is a frame of the scope and its call is
listed; the root's own call is sent by neither contract, so its observation holds. -/
theorem saltRootStep {hist : History} {run : List Item} {read : World} {t : U256} {L : List Item}
    (h : CarryHypsW hist run read t L) {root : TopLevel.Execution}
    (scopeOf : succeeded root.settled = true → ScopeFrame L (rootNode root))
    (ownOf : succeeded root.settled = true →
      Item.call ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩ (did root.run)
        (settledWorld root) ∈ everywhere L)
    (codeP : RootCodeAt root Posm.addr Posm.code) (codeM : RootCodeAt root manager managerCode)
    (entry : enterWith root.frame root.frame.checkpoint = .run root.running)
    (notP : root.frame.message.context.caller ≠ Posm.addr)
    (notM : root.frame.message.context.caller ≠ manager)
    (atCheckpoint : IntegrityInvIn hist run read t root.frame.checkpoint.world) :
    IntegrityInvIn hist run read t (settledWorld root) ∧
      ∀ x ∈ everywhere [executionDid root], NoSaltCall t x := by
  obtain ⟨atEntry, settles⟩ := root_books codeP codeM entry
  have ctx : root.running.context = root.frame.message.context := (Frame.enterWith_run entry).2.1
  have sender : senderOf (rootNode root) = root.frame.message.context.caller := by
    change root.running.context.caller = _
    rw [ctx]
  have frmOf : succeeded root.settled = true →
      CarryFrmW hist run read t L (rootNode root) := fun kept =>
    { scope := scopeOf kept
      finished := root_finished kept
      own := ⟨⟨none, root.frame.message, true, root.running.state.world, root.settled⟩, did root.run,
        settledWorld root, ownOf kept, ctx.symm, kept⟩
      notMulticall := fun _ isManager => absurd (sender.symm.trans isManager) notM
      callback := fun _ _ isManager => absurd (sender.symm.trans isManager) notM
      unlockLock := fun _ _ isPosm => absurd (sender.symm.trans isPosm) notP
      notLiquidity := fun _ isPosm _ => absurd (sender.symm.trans isPosm) notP }
  refine (saltCarry h).rootKept root frmOf atCheckpoint (fun inv => inv.of_sameBooks atEntry)
    (fun kept exits => by
      obtain ⟨e, out, same⟩ := settles kept
      exact (exits e out).of_sameBooks same)
    (fun _ _ => ?_)
  unfold executionDid
  intro _ _ _ fromPosm
  exact absurd fromPosm notP

/-! ## 2. The salt carry over the block in progress -/

/-- **The salt carry over the block in progress**, under the premises of `keptLanding`: every call
of what the block in progress did before the transaction is observed (`NoSaltCall`). -/
theorem saltLanding {gasFigure : Lp.GasFigure} {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {read : World}
    (forks : UnderManagerForks hist) (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (atRead : AtBlockEnd hist readAt read) (sends : SendsAs gasFigure landing tx admitted held ask)
    (isRun : IsRunAs landing tx admitted execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    ∀ x ∈ everywhere (didSoFar landing), NoSaltCall held.t x := by
  obtain ⟨runs, runsSpan, callsBack, callsBackSpan⟩ := spanCodeFacts forks readEnds sends isRun
  have fwdSpan := managerForwardsInSpan gasFigure hist freshAt posmFreshAt readAt held ask landing tx admitted
    execution forks readEnds sends isRun
  obtain ⟨existing, -, slotsRun⟩ := span_reading forks readEnds atRead apart.1
  obtain ⟨readIn, -⟩ := existing.1
  have filed : KeyFiled read held.t := keyFiled_of_poolKey rfl existing.2.2
  obtain ⟨ends, -⟩ := keptSpanBlocks hist _ freshAt posmFreshAt readAt held.t read forks readEnds.1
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
  obtain ⟨-, saltRoots⟩ := recorded_books fork.1 fork.2
    (fun _ _ same inv => IntegrityInvIn.of_sameBooks same inv) joined
    (fun root member codeP codeM entry notP notM atCheckpoint => by
      rw [executions_joined] at member
      exact saltRootStep carryHyps
        (fun kept => ScopeFrame.ofListedRoot ((roots root member).facts codeM) codeP (listedRoot root member) kept)
        (root_call_listed (listedRoot root member)) codeP codeM entry notP notM atCheckpoint)
    ⟨codesAt_now forks readEnds.1, atNow⟩
  rw [executions_joined] at saltRoots
  intro x member
  obtain ⟨root, inRoots, inRoot⟩ := mem_everywhere_executions member
  exact saltRoots root inRoots x inRoot

/-! ## 3. Where the salt carry observed every call, no operation is a liquidity call on the position -/

/-- **A call the salt carry observed is no liquidity call on the position**: an operation on a pool
is a successful call to the manager that ran code, and a liquidity call on `Lp.position read t` is
one the position manager sends with `t` as salt. -/
theorem not_liquidityCall_of_noSalt {read : World} {t : U256} {key : PoolKey} {op : PoolOp}
    (observed : NoSaltCall t (.call op.call op.inside op.after)) (isOp : isOpOn key op.call = true) :
    ¬ op.IsLiquidityCallOn (Lp.position read t) := by
  unfold isOpOn at isOp
  obtain ⟨toManager, ran, kept, -, -⟩ := of_decide_eq_true isOp
  intro liquidityCall
  obtain ⟨sel, named⟩ := liquidityCall
  have fromPosm : op.call.message.context.caller = Posm.addr := congrArg Pos.owner named
  have salt : Nat.toU256 (calldataWord op.call.message.context.calldata 8) = t := congrArg Pos.salt named
  refine observed toManager ran kept fromPosm sel ?_
  rw [← salt, U256.toNat_toU256_of_lt]
  exact U256.toNat_lt _

/-- **No liquidity call on the position among the operations on a pool in what code did**, when the
salt carry observed every call of it. -/
theorem undisturbed_opsAmong_of_noSalt {items : List Item} {read : World} {t : U256} {key : PoolKey}
    (observed : ∀ x ∈ everywhere items, NoSaltCall t x) (count : Nat) :
    Undisturbed ((opsAmong items key).map Moment.op) (Lp.position read t) 0 count := by
  intro between op _ _ at_
  obtain ⟨moment, member, eq⟩ := List.mem_map.mp (List.mem_of_getElem? at_)
  cases eq
  obtain ⟨seen, isOp⟩ := mem_opsOf.mp member
  exact not_liquidityCall_of_noSalt (observed _ seen) isOp

/-- **No liquidity call on the position among the operations on any pool in what the block in
progress did before the transaction**, under the premises of `keptLanding`. -/
theorem undisturbed_didSoFar {gasFigure : Lp.GasFigure} {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution} {read : World}
    (forks : UnderManagerForks hist) (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (atRead : AtBlockEnd hist readAt read) (sends : SendsAs gasFigure landing tx admitted held ask)
    (isRun : IsRunAs landing tx admitted execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) (key : PoolKey) (count : Nat) :
    Undisturbed ((opsAmong (didSoFar landing) key).map Moment.op) (Lp.position read held.t) 0 count :=
  undisturbed_opsAmong_of_noSalt
    (saltLanding forks readEnds atRead sends isRun quiet noZero apart) count

/-! ## 4. The blocks after the reading, over the span's run -/

/-- **No liquidity call on the position among the moments of the history from the end of block
`readAt`**, under the premises of `keptLanding`: `v4_conduct_gives_undisturbed_proved`'s argument,
with the salt carry over the span's run. -/
theorem undisturbed_blocks_span {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) (key : PoolKey) (count : Nat) :
    Undisturbed (momentsOnPool hist key freshAt) (Lp.position read held.t)
      (blockEndPlace hist key freshAt readAt) count := by
  obtain ⟨runs, -, callsBack, -⟩ := spanCodeFacts forks readEnds sends isRun
  have forwards := managerForwards hist freshAt posmFreshAt readAt forks readEnds.1
  obtain ⟨existing, -, slotsRun⟩ := span_reading forks readEnds atRead apart.1
  obtain ⟨readIn, -⟩ := existing.1
  have filed : KeyFiled read held.t := keyFiled_of_poolKey rfl existing.2.2
  obtain ⟨ends, -⟩ := keptSpanBlocks hist _ freshAt posmFreshAt readAt held.t read forks readEnds.1
    existing runs callsBack slotsRun quiet.1 noZero.1.1 apart.2.1
  intro between op le _ at_
  obtain ⟨blk, member, opIn⟩ :=
    op_mem_opsIn_of_blockEndPlace_le hist key freshAt readAt readEnds.1.2.1 readIn at_ le
  obtain ⟨item, isOp⟩ := mem_opsIn.mp opIn
  obtain ⟨j, inHist, jLe, rfl⟩ := exists_getElem_of_mem_drop member
  obtain ⟨n, rfl⟩ : ∃ n, j = n + 1 := ⟨j - 1, by omega⟩
  have salted := blockSaltCarry posmFrameRules hist _ freshAt posmFreshAt readAt held.t read n inHist forks
    readEnds.1 existing runs callsBack forwards filed slotsRun (by omega) (quiet.1 _ member)
    (noZero.1.1 _ member) (apart.2.1 _ member) (ends n (by omega) (Nat.lt_of_succ_lt inHist))
  exact not_liquidityCall_of_noSalt (salted _ item) isOp

/-! ## 5. Joined -/

/-- **No liquidity call on the position among the moments of the history and the operations of
the block in progress before the transaction**, from the end of block `readAt`, for every count
within that list, under the premises of `keptLanding`. -/
theorem undisturbed_landing {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) (key : PoolKey) (count : Nat) :
    Undisturbed (momentsOnPool hist key freshAt ++ (opsAmong (didSoFar landing) key).map Moment.op)
      (Lp.position read held.t) (blockEndPlace hist key freshAt readAt) count :=
  undisturbed_append
    (undisturbed_blocks_span forks readEnds atRead sends isRun quiet noZero apart key _)
    (undisturbed_didSoFar forks readEnds atRead sends isRun quiet noZero apart key _)

/-- **The same, read in `momentsThrough`**: for every count that stays within the moments of the
history and the operations of the block in progress before the transaction. -/
theorem undisturbed_through_landing {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) (key : PoolKey) (count : Nat)
    (within : blockEndPlace hist key freshAt readAt + count ≤
      (momentsOnPool hist key freshAt ++ (opsAmong (didSoFar landing) key).map Moment.op).length) :
    Undisturbed (momentsThrough hist key freshAt landing execution) (Lp.position read held.t)
      (blockEndPlace hist key freshAt readAt) count := by
  have split : momentsThrough hist key freshAt landing execution =
      (momentsOnPool hist key freshAt ++ (opsAmong (didSoFar landing) key).map Moment.op) ++
        (opsAmong [executionDid execution] key).map Moment.op := by
    unfold momentsThrough
    show momentsOnPool hist key freshAt ++
        (opsOf key (didSoFar landing ++ [executionDid execution])).map Moment.op =
      (momentsOnPool hist key freshAt ++ (opsOf key (didSoFar landing)).map Moment.op) ++
        (opsOf key [executionDid execution]).map Moment.op
    rw [opsOf_append, List.map_append, List.append_assoc]
  rw [split]
  exact undisturbed_append_left
    (undisturbed_landing forks readEnds atRead sends isRun quiet noZero apart key count) within

end Blanc.V4.Proof
