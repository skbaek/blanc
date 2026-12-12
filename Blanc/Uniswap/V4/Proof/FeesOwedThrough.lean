import Blanc.Uniswap.V4.Proof.FeesOwedInProgress
import Blanc.Uniswap.V4.Proof.FeesOwedRemovalPlace
import Blanc.Uniswap.V4.Proof.FeesOwedReplyBridges
import Blanc.Uniswap.V4.Proof.IntegritySpanBlocks
import Blanc.Uniswap.V4.Proof.WithdrawalJoinPayments

/-!
# The fee chain through the block in progress and the transaction

`v4_withdrawal_pays_headline` reads the pool's moments through the block in progress and the
transaction (`momentsThrough`). This file shows they form a chain of moments (`MomentChain`) from
the end of the block the manager is read fresh at, under the withdrawal headline's own hash premise
(`AccountSlotsApart` over the block so far and what the transaction's call tried, the form
`ManagerSlotsApart` takes), and reads the fees a liquidity call among them reports off that chain.

* `MomentChain.toLastBlockEnd`: a chain whose last moment is a block end also ends at that block
  end's world.
* `momentsOnPool_getLast`: the last of the history's moments is the end of its last block.
* `attempt_hashedAmong`: what the manager hashed in what a successful transaction's call did is
  among what it hashed in what the call tried (`attempt`).
* `momentsThrough_momentChain`: the chain, over the seeds the hash premise lists.
* `momentsThrough_momentChain_as_read`: its instance for `ManagerSlotsApart` of a position as read.
* `feesReported_eq_lpFeesOwed_through`, `feesReported_eq_lpFeesOwed_of_removal`: a liquidity call
  on the position among those moments, and in particular one in what the transaction's call did,
  reports `Lp.feesOwed` where it reads the pool.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

/-! ## 1. The history's moments end where the history ends -/

/-- **A chain of moments whose last moment is a block end ends at that block end's world.** -/
theorem MomentChain.toLastBlockEnd {S : List Bytes} {key : PoolKey} {w₀ wEnd w : World}
    {ms : List Moment} (chain : MomentChain S key w₀ ms wEnd)
    (lastEnd : ms.getLast? = some (.blockEnd w)) : MomentChain S key w₀ ms w := by
  refine ⟨chain.head, chain.step, fun i m hm hi => ?_, fun empty => ?_⟩
  · rw [List.getLast?_eq_getElem?, show ms.length - 1 = i by omega, hm] at lastEnd
    cases Option.some.inj lastEnd
    exact QuietOnPool.refl S key w
  · subst empty
    cases lastEnd

/-- The last of a list followed by blocks' moments, each block's ending in its end. -/
private theorem getLast_blocks {cfg : ChainConfig} (key : PoolKey) :
    ∀ (blocks : List (Block.Run cfg)) (init : List Moment) (w : World),
      init.getLast? = some (.blockEnd w) →
      (init ++ blocks.flatMap fun (b : Block.Run cfg) =>
          (opsIn b key).map Moment.op ++ [Moment.blockEnd (stateWorld b.post.state)]).getLast? =
        some (Moment.blockEnd ((blocks.getLast?.map fun (b : Block.Run cfg) =>
          stateWorld b.post.state).getD w))
  | [], init, w, last => by
    simp only [List.flatMap_nil, List.append_nil, List.getLast?_nil, Option.map_none,
      Option.getD_none, last]
  | b :: rest, init, w, last => by
    rw [List.flatMap_cons, ← List.append_assoc, ← List.append_assoc]
    have ih := getLast_blocks key rest (init ++ (opsIn b key).map Moment.op ++
      [.blockEnd (stateWorld b.post.state)]) (stateWorld b.post.state)
      (by rw [List.getLast?_append, List.getLast?_singleton]; rfl)
    rw [ih, List.getLast?_cons]
    cases rest.getLast? with
    | none => rfl
    | some _ => rfl

/-- **The last of the history's moments is the end of its last block**, where the history ends. -/
theorem momentsOnPool_getLast (hist : History) (key : PoolKey) {k : Nat} (inHist : k < hist.runs.length) :
    (momentsOnPool hist key k).getLast? = some (.blockEnd (stateWorld hist.now.state)) := by
  unfold momentsOnPool
  rw [List.getElem?_eq_getElem inHist]
  rw [getLast_blocks key (hist.runs.drop (k + 1)) _ (stateWorld hist.runs[k].post.state) rfl]
  have lastPost := isHistory_last_post hist.isHistory (by omega)
  congr 2
  by_cases more : k + 1 < hist.runs.length
  · rw [List.getLast?_drop, ite_eq_right (by omega), List.getLast?_eq_getElem?,
      List.getElem?_eq_getElem (by omega)]
    simp only [Option.map_some, Option.getD_some]
    rw [lastPost]
  · rw [List.drop_eq_nil_of_le (by omega)]
    simp only [List.getLast?_nil, Option.map_none, Option.getD_none]
    simp only [show k = hist.runs.length - 1 by omega, lastPost]

/-! ## 2. The seeds of the transaction's call -/

/-- **What the manager hashed in what a successful call did is among what it hashed in what the
call tried**: the seeds the withdrawal headline's hash premise lists (`hashedBy` over the block so
far and `attempt execution`) hold the manager's hashes in the transaction's call when it succeeds. -/
theorem attempt_hashedAmong {pre : List Item} (execution : TopLevel.Execution) {S₀ : List Bytes}
    (listed : ∀ x ∈ hashedBy manager (pre ++ [attempt execution]), x ∈ S₀) :
    succeeded execution.settled = true → HashedAmong S₀ (did execution.run) := by
  intro ok item seen hashed hashes
  cases item with
  | call => cases hashes
  | step b =>
    have finished : Frame.rawFinished execution.outcome = true :=
      Frame.finished_of_settlementCommits (frame := execution.frame) ok
    rw [← keeping_never_tried execution.run (fun out exited => by cases exited; exact finished)]
      at seen
    have kept := step_mem_everywhere_keeping Lp.Ours (tried execution.run) seen
    have inAttempt : Item.step b ∈ everywhere [attempt execution] := by
      change Item.step b ∈ everywhere [Item.call (ownCall execution).made.call
        (keeping Lp.Ours (tried execution.run)) (ownCall execution).made.after]
      rw [everywhere, everywhere, List.append_nil]
      exact List.mem_cons_of_mem _ kept
    exact listed hashed (List.mem_filterMap.mpr
      ⟨_, mem_everywhere_append.mpr (Or.inr inAttempt), hashes⟩)

/-! ## 3. The chain through the transaction -/

/-- **The pool's moments through the block in progress and the transaction are a chain of
moments**, from the end of the block `k` the manager is read fresh at to where the transaction's
call settles, over the seeds the withdrawal headline's hash premise lists: what the manager hashed
in the history, in the block so far and in what the call tried, and the words `watched` (the
manager's constants and the pool's id among them). The block's earlier top-level calls enter as
`RootEntry` says (`Lp.landing_rootsOK`), and the transaction's call is its run for an admission
(`IsRunAs`) and enters so too (`execution_rootEntry`). -/
theorem momentsThrough_momentChain {hist : History} (forks : UnderManagerForks hist) {k : Nat}
    (fresh : FreshAtBlockEnd hist k) (landing : BlockInProgress hist)
    (rootsOK : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root)
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (admits : AdmittedNext landing tx admitted) (run : IsRunAs landing tx admitted execution)
    {watched : List Bytes}
    (apart : AccountSlotsApart manager plainSlots hist (didSoFar landing ++ [attempt execution])
      watched)
    (constants : ∀ x ∈ constantPres, x ∈ watched) {key : PoolKey} (idListed : key.idPre ∈ watched) :
    let S := managerHashed hist ++ hashedBy manager (didSoFar landing ++ [attempt execution]) ++
      watched
    PreApart (S ++ constantPres) ∧
      MomentChain S key (stateWorld (hist.runs[k]'fresh.1).post.state)
        (momentsThrough hist key k landing execution) (settledWorld execution) := by
  intro S
  have all : SlotsApart plainSlots S := apart
  let L := hashedBy manager (didSoFar landing ++ [attempt execution]) ++ watched
  have SL : S = managerHashed hist ++ L := List.append_assoc _ _ _
  have separated : NoSlotCollision hist L.toFinset := by
    refine all.mono fun x member => ?_
    simp only [S, L, List.mem_append, Finset.mem_toList, List.mem_toFinset] at member ⊢
    rcases member with (inHist | inRun | inWatched) | inConst
    · exact Or.inl (Or.inl inHist)
    · exact Or.inl (Or.inr inRun)
    · exact Or.inr inWatched
    · exact Or.inr (constants x inConst)
  have preApart : PreApart (S ++ constantPres) := by
    refine SlotsApart.preApart hist (all.mono fun x member => ?_)
      (fun x member => List.mem_append_right _ member)
    rcases List.mem_append.mp member with inS | inConst
    · exact inS
    · exact List.mem_append_right _ (constants x inConst)
  refine ⟨preApart, ?_⟩
  -- The history's moments, to where the history ends.
  obtain ⟨wEnd, histChain⟩ := momentsOnPool_momentChain forks separated fresh
    (List.mem_append_right _ idListed)
  have histChain' := histChain.toLastBlockEnd (momentsOnPool_getLast hist key fresh.1)
  rw [← SL] at histChain'
  -- The block so far.
  obtain ⟨-, ⟨G', booksLanding⟩, soFarChain⟩ :=
    didSoFar_opChain_of_slotsApart forks fresh landing rootsOK apart constants idListed
  -- The transaction's call.
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨landingCode, -⟩ := landing_rootCode forks fresh landing
  have rootOK : RootEntry execution := execution_rootEntry admits run
  obtain ⟨prepared, f, ⟨prepares, refund, framed⟩, entered⟩ := run
  have rootCode := (transactionStart_rootCode noGas landingCode prepares framed entered).1
  obtain ⟨inputCode, inputBlock, mgrAtInput⟩ :=
    transaction_prepare_code managerCode_size_ne landingCode prepares
  have inputNoGas : prepared.input.message.context.block.rules.stateGas = none := by
    rw [inputBlock]
    exact noGas
  have unM := transaction_prepare_storageUnchanged (a := manager)
    (by rw [landingCode]; exact managerCode_size_ne) prepares
  have keptM := prepare_accountKept
    (holdsContractCode_of managerCode_size_ne Owed.managerCode_not_designator mgrAtInput)
    inputNoGas framed
  obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some entered
  have toCheckpoint : StorageUnchanged manager landing.world.state f.checkpoint.world.state :=
    StorageUnchanged.trans unM keptM.storage
  have preApart' : PreApart (managerHashed hist ++
      hashedBy manager (didSoFar landing ++ [attempt (TopLevel.Execution.ofEntry f running entry)]) ++
      watched ++ constantPres) := preApart
  obtain ⟨-, callChain⟩ := seededRoot_opChain preApart' rootOK
    (attempt_hashedAmong _ fun x member => List.mem_append_right _ member) entry rootCode
    (relOn_of_storageUnchanged toCheckpoint booksLanding) idListed
  have callChain' := callChain.prependQuiet (.of_storageUnchanged toCheckpoint)
  -- Joined.
  have joined := histChain'.append
    (MomentChain.ofOpChain (soFarChain.append callChain'))
  unfold momentsThrough
  rw [← opsOf_eq_opsAmong, opsOf_append]
  exact joined

/-- **The chain through the transaction, for a position as read**: `momentsThrough_momentChain`
with the hash premise `ManagerSlotsApart` of position `t` at world `w` (the form `SlotsApartAsRead`
states), on the position's pool; its seeds hold the position's words. -/
theorem momentsThrough_momentChain_as_read {hist : History} (forks : UnderManagerForks hist)
    {k : Nat} (fresh : FreshAtBlockEnd hist k) (landing : BlockInProgress hist)
    (rootsOK : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root)
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (admits : AdmittedNext landing tx admitted) (run : IsRunAs landing tx admitted execution)
    {w : World} {t : U256}
    (apart : ManagerSlotsApart hist w t (didSoFar landing ++ [attempt execution])) :
    ∃ S : List Bytes, (∀ pre ∈ (Lp.position w t).readPre, pre ∈ S) ∧
      PreApart (S ++ constantPres) ∧
      MomentChain S (Lp.poolKey w t) (stateWorld (hist.runs[k]'fresh.1).post.state)
        (momentsThrough hist (Lp.poolKey w t) k landing execution) (settledWorld execution) := by
  unfold ManagerSlotsApart managerPositionWords at apart
  obtain ⟨preApart, chain⟩ := momentsThrough_momentChain forks fresh landing rootsOK admits run apart
    (fun x member => List.mem_append_right _ member) (by
      refine List.mem_append_left _ (List.mem_append_left _ (Finset.mem_toList.mpr ?_))
      refine Finset.mem_union_left _ ?_
      unfold listedPre
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨_, Finset.mem_singleton_self _, List.mem_toFinset.mpr List.mem_cons_self⟩)))
  refine ⟨_, ?_, preApart, chain⟩
  intro x member
  refine List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _
    (Finset.mem_toList.mpr ?_)))
  refine Finset.mem_union_left _ ?_
  unfold listedPre
  exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨_, Finset.mem_singleton_self _, List.mem_toFinset.mpr member⟩))

/-! ## 4. The fees a liquidity call through the transaction reports -/

/-- **A liquidity call among the moments through the transaction reports `Lp.feesOwed`**, on each
side: under the withdrawal headline's premises (the manager fresh at the end of block `k`, the
hash premise `ManagerSlotsApart` of position `t` as read at `w` over the block so far and what the
transaction's call tried), a successful liquidity call among `momentsThrough` on the position token
`t` names where it reads the pool, when that is the position as read and the pool has two
currencies, reports the fees owed to it there. -/
theorem feesReported_eq_lpFeesOwed_through {hist : History} (forks : UnderManagerForks hist)
    {k : Nat} (fresh : FreshAtBlockEnd hist k) (landing : BlockInProgress hist)
    (rootsOK : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root)
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (admits : AdmittedNext landing tx admitted) (run : IsRunAs landing tx admitted execution)
    {w : World} {t : U256}
    (apart : ManagerSlotsApart hist w t (didSoFar landing ++ [attempt execution]))
    {place : Nat} {op : PoolOp}
    (atPlace : (momentsThrough hist (Lp.poolKey w t) k landing execution)[place]? = some (.op op))
    (same : Lp.position op.reads t = Lp.position w t)
    (named : op.IsLiquidityCallOn (Lp.position op.reads t)) {out : Bytes}
    (reply : replyBytes? op.call.result = some out)
    (distinct : (Lp.poolKey op.reads t).currency0 ≠ (Lp.poolKey op.reads t).currency1)
    (side : Side) :
    feesReported out side = Lp.feesOwed op.reads t side.idx := by
  obtain ⟨S, listed, preApart, chain⟩ :=
    momentsThrough_momentChain_as_read forks fresh landing rootsOK admits run apart
  exact feesReported_eq_lpFeesOwed_of_chain fresh.2 preApart chain atPlace
    (congrArg Pos.key same) (by rw [same]; exact listed) named reply distinct side

/-- **The withdrawal's removal reports `Lp.feesOwed`**: `feesReported_eq_lpFeesOwed_through` for a
liquidity call on the position among the operations on its pool in what the transaction's call
did, the removal `v4_withdrawal_pays_headline` names (`removal_in_momentsThrough`). -/
theorem feesReported_eq_lpFeesOwed_of_removal {hist : History} (forks : UnderManagerForks hist)
    {k : Nat} (fresh : FreshAtBlockEnd hist k) (landing : BlockInProgress hist)
    (rootsOK : ∀ root ∈ landing.pre.executions ++ landing.txs.executions, RootEntry root)
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (admits : AdmittedNext landing tx admitted) (run : IsRunAs landing tx admitted execution)
    {w : World} {t : U256}
    (apart : ManagerSlotsApart hist w t (didSoFar landing ++ [attempt execution]))
    {removal : PoolOp} (member : removal ∈ opsOf (Lp.poolKey w t) [executionDid execution])
    (same : Lp.position removal.reads t = Lp.position w t)
    (named : removal.IsLiquidityCallOn (Lp.position removal.reads t)) {out : Bytes}
    (reply : replyBytes? removal.call.result = some out)
    (distinct : (Lp.poolKey removal.reads t).currency0 ≠ (Lp.poolKey removal.reads t).currency1)
    (side : Side) :
    feesReported out side = Lp.feesOwed removal.reads t side.idx := by
  have inHist : k < hist.runs.length := fresh.1
  obtain ⟨count, atCount⟩ := removal_in_momentsThrough (key := Lp.poolKey w t) (readAt := k)
    (Nat.le_refl k) inHist (landing := landing) member
  exact feesReported_eq_lpFeesOwed_through forks fresh landing rootsOK admits run apart atCount same
    named reply distinct side

end Blanc.V4.Headline
