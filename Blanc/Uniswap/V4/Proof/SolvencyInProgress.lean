import Blanc.Uniswap.V4.Proof.SolvencyMidSession
import Blanc.Chain.HistoryInProgress

/-!
# Solvency in a block in progress

The solvency headlines speak of the blocks of a history. A transaction about to run is in a block
that is not yet one: the block has no record until it ends. This file carries the solvency
invariant across that gap, by the same induction as the headlines' (`seededBody_token`,
`seededBody_ether`), which asks nothing of a history.

* `hashedIn`, `SlotsApart.preApart`: the hash premise over what the manager hashed in the history
  and in a stretch of execution outside it.
* `blockTokenAt_historyEnd`, `blockEtherAt_historyEnd`: under the headlines' premises, the book is
  covered in the state the history ends in.
* `v4_token_block_in_progress`, `v4_ether_block_in_progress`: from there, across operations of a
  block in progress that have run: the book is covered in the state they end in, where the next
  transaction lands, and the invariant holds along the calls they made.
* `rootStart_token`, `rootStart_ether`: from a state where the book is covered to the world a
  top-level call's code starts in, whatever the call does afterwards: the invariant holds there
  and the manager's transient storage is empty. `transactionStart_token` and
  `transactionStart_ether` read them for a transaction's own call.
* `v4_solvent_at_next_call_given_honesty`, `v4_solvent_at_next_call_ether`: solvency in the world
  the next transaction's call starts in, whether or not the call succeeds.
* `v4_token_block_in_progress_by_rules`, `v4_token_at_next_call_by_rules`,
  `v4_solvent_at_next_call_by_rules`: the same for a token that obeys the rules of
  `v4_solvent_by_rules_headline` in the history and along the block so far (`RulesOver`).

The given-honesty statements take the token's honesty over the block so far in the form the
induction uses (`within`, `TokenRecorded`), as `v4_solvent_given_honesty` does for a block of a
history; the by-rules statements derive it (`rulesGiveHonesty_over`, `body_everyCallOK`).
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof
open Blanc.Lift.UniswapV4.PoolManager

/-! ## 1. The hash premise over a stretch outside the history -/

/-- **What the manager hashed in a stretch of execution**, as `managerHashed` lists it for the
blocks of a history. -/
def hashedIn (items : List Item) : List Bytes := (everywhere items).filterMap managerHash?

/-- Seeds that hold what the manager hashed in a stretch hold every hash of the stretch. -/
theorem hashedAmong_of_hashedIn {S₀ : List Bytes} {items : List Item}
    (holds : ∀ x ∈ hashedIn items, x ∈ S₀) : HashedAmong S₀ items :=
  fun item seen pre hashed => holds pre (List.mem_filterMap.mpr ⟨item, seen, hashed⟩)

/-- **Preimages kept apart, the manager's constants among them, are apart slot by slot**: the form
of the hash premise the induction uses, from the form the headlines state, for any list of
preimages. The history only supplies a chain to read `NoSlotCollision.preApart` on. -/
theorem SlotsApart.preApart (hist : History) {P : List Bytes} (apart : SlotsApart plainSlots P)
    (constants : ∀ x ∈ constantPres, x ∈ P) : PreApart P := by
  have inP : ∀ x ∈ managerHashed (History.empty hist.cfg hist.start) ++ P.toFinset.toList ++
      constantPres, x ∈ P := by
    intro x member
    rcases List.mem_append.mp member with member | member
    · rcases List.mem_append.mp member with member | member
      · exact (List.not_mem_nil member).elim
      · exact List.mem_toFinset.mp (Finset.mem_toList.mp member)
    · exact constants x member
  have empty : NoSlotCollision (History.empty hist.cfg hist.start) P.toFinset := by
    unfold NoSlotCollision ManagerHashesApart SlotsApart
    exact ⟨fun x hx y hy ne => apart.1 x (inP x hx) y (inP y hy) ne, fun x hx => apart.2 x (inP x hx)⟩
  exact empty.preApart fun p member =>
    List.mem_append_left _ (List.mem_append_right _
      (Finset.mem_toList.mpr (List.mem_toFinset.mpr member)))

/-! ## 2. Where the history ends -/

/-- **The book in a token is covered where the history ends**, under the premises of
`v4_solvent_given_honesty` through the last block. -/
theorem blockTokenAt_historyEnd {hist : History} (forks : UnderManagerForks hist) {c : Token}
    {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (honest : TokenHonest c hist (freshAt + 1) (hist.runs.length - 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres)) :
    BlockTokenAt (S₀ ++ listed) c hist.now.state (stateWorld hist.now.state) := by
  obtain ⟨inHist, freshState⟩ := fresh
  have atLast := (blocks_token forks ⟨inHist, freshState⟩ honest seeds apart
    (hist.runs.length - 1) (by omega) (by omega) (Nat.le_refl _)).1
  rw [isHistory_last_post hist.isHistory (by omega)] at atLast
  exact atLast

/-- **The book in ether is covered where the history ends**, under the premises of
`v4_solvent_ether_headline`. -/
theorem blockEtherAt_historyEnd {hist : History} (forks : UnderManagerForks hist)
    {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (fits : EtherFitsFrom hist (freshAt + 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres)) :
    BlockEtherAt (S₀ ++ listed) hist.now.state := by
  obtain ⟨inHist, freshState⟩ := fresh
  have atLast := (blocks_ether forks ⟨inHist, freshState⟩ fits seeds apart
    (hist.runs.length - 1) (by omega) (by omega)).1
  rw [isHistory_last_post hist.isHistory (by omega)] at atLast
  exact atLast

/-! ## 3. Across the operations a block in progress has run -/

/-- **The token invariant in a block in progress.** Under the premises of
`v4_solvent_given_honesty` through the history's last block: operations of a block without state
gas have run from the state the history ends in, the token is honest towards the manager along
what they did (`within`, `TokenRecorded`), and the seeds hold what the manager hashed in the
history and in them. Then the book is covered in the state they end in, against the manager's
balance in the last world `within` reaches, and the token invariant holds along the calls they
made. -/
theorem v4_token_block_in_progress {hist : History} (forks : UnderManagerForks hist) {c : Token}
    {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (honest : TokenHonest c hist (freshAt + 1) (hist.runs.length - 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {before : Body.InterimResult}
    (atEnd : before.state = hist.now.state)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx before ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (recorded : ∀ item ∈ everywhere (ran.executions.map executionDid), TokenRecorded S₀ c item)
    {left : Nat} {last : World}
    (falls : within manager c.addr (fun w => c.balance w manager) 0 (stateWorld hist.now.state)
      (ran.executions.map executionDid) = some (left, last)) :
    BlockTokenAt (S₀ ++ listed) c ran.final.state last ∧
      TokenAlong (S₀ ++ listed) c 0 (ran.executions.map executionDid) := by
  have start : BlockTokenAt (S₀ ++ listed) c before.state (stateWorld hist.now.state) := by
    rw [atEnd]
    exact blockTokenAt_historyEnd forks fresh honest seeds apart
  cases ran with
  | mk records final =>
    exact seededBody_token apart noGas executed
      (fun r member root entered => rootsOK root (List.mem_filterMap.mpr ⟨r, member, entered⟩))
      recorded falls start

/-- **The ether invariant in a block in progress.** Under the premises of
`v4_solvent_ether_headline`: operations of a block without state gas have run from the state the
history ends in, none of them a reward, the ether in existence there with what they credit fits
in a word, and the seeds hold what the manager hashed in the history and in them. Then the book
is covered in the state they end in, and the ether invariant holds along the calls they made. -/
theorem v4_ether_block_in_progress {hist : History} (forks : UnderManagerForks hist)
    {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (fits : EtherFitsFrom hist (freshAt + 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {before : Body.InterimResult}
    (atEnd : before.state = hist.now.state)
    (noRewards : ∀ op ∈ ops, NotReward op)
    (budget : totalEther hist.now.state + (ops.map opW).sum < 2 ^ 256)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx before ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (hashed : HashedAmong S₀ (ran.executions.map executionDid)) :
    BlockEtherAt (S₀ ++ listed) ran.final.state ∧
      EtherAlong (S₀ ++ listed) 0 (ran.executions.map executionDid) := by
  have start : BlockEtherAt (S₀ ++ listed) before.state := by
    rw [atEnd]
    exact blockEtherAt_historyEnd forks fresh fits seeds apart
  cases ran with
  | mk records final =>
    exact seededBody_ether apart noGas noRewards (by rw [atEnd]; exact budget) executed
      (fun r member root entered => rootsOK root (List.mem_filterMap.mpr ⟨r, member, entered⟩))
      hashed start

/-! ## 4. Where a top-level call's code starts -/

/-- **The token invariant where a top-level call's code starts**, whatever the call does
afterwards. The book is covered in the state the top-level message is prepared from, against the
manager's balance in a world `wCur`, and that balance has not fallen in the world the code starts
in. Then the token invariant holds there, with nothing unposted, and the manager's transient
storage is empty. -/
theorem rootStart_token {S : List Bytes} {c : Token} {input : TopLevel.Input} {f : Frame}
    {refund : Nat} (noGas : input.message.context.block.rules.stateGas = none)
    (coded : input.checkpoint.world.state.getCode manager = managerCode)
    (emptyTransient : input.checkpoint.world.transientStorage = .empty)
    (prepared : TopLevel.prepare input = .ok (.frame f.message f.checkpoint refund))
    {running : Frame.Running} (entry : enterWith f f.checkpoint = .run running)
    {wCur : World} (covered : BlockTokenAt S c input.checkpoint.world.state wCur)
    (noFall : c.balance wCur manager ≤ c.balance running.state.world manager) :
    TokenState S c 0 running.state.world 0 ∧ ∀ k, tload manager running.state.world k = 0 := by
  have contract : HoldsContractCode input.checkpoint.world manager := by
    change (input.checkpoint.world.state.getCode manager).size ≠ 0 ∧
      ¬ isValidDelegation (input.checkpoint.world.state.getCode manager)
    rw [coded]
    exact ⟨managerCode_size_ne, Owed.managerCode_not_designator⟩
  have keptPrepare := prepare_accountKept contract noGas prepared
  have checkpointCode : (f.checkpoint.world.state.get manager).code.size ≠ 0 := by
    rw [show (f.checkpoint.world.state.get manager).code =
      (input.checkpoint.world.state.get manager).code from keptPrepare.code]
    exact contract.1
  have target := prepared_deposit_other checkpointCode prepared
  have keptEntry := (enterWith_keeps_account manager f f.checkpoint
    (protected_of_code checkpointCode) target).1 running entry
  obtain ⟨_, G, related, le⟩ := covered
  have words : ∀ k, sload manager f.checkpoint.world k =
      sload manager (stateWorld input.checkpoint.world.state) k := fun k => keptPrepare.sload_eq k
  have transient : ∀ k, tload manager f.checkpoint.world k = 0 := fun k =>
    (keptPrepare.tload_eq k).trans (tload_of_emptyTransient manager emptyTransient k)
  have bookEq : book S f.checkpoint.world G c.addr =
      book S (stateWorld input.checkpoint.world.state) G c.addr :=
    book_drop words transient (fun x _ => tload_stateWorld_zero _ _) G c.addr
  have lockFacts : LockFactsOn S f.checkpoint.world := LockFactsOn.of_emptyTransient transient
  refine ⟨⟨lockFacts.of_words (.of_kept keptEntry), fun _ => rfl, G,
    relOn_words (.of_kept keptEntry) (relOn_sload words related), ?_, ?_⟩,
    fun k => (keptEntry.tload_eq k).trans (transient k)⟩
  · rw [book_words (.of_kept keptEntry), bookEq, Int.cast_zero, Nat.cast_zero, add_zero, add_zero]
    have rise : (c.balance wCur manager : ℚ) ≤ (c.balance running.state.world manager : ℚ) := by
      exact_mod_cast noFall
    linarith
  · intro synced
    rw [syncedCurrency_words (.of_kept keptEntry), syncedCurrency_drop transient] at synced
    exact absurd synced.symm c.addr_ne_zero

/-- **The ether invariant where a top-level call's code starts**, whatever the call does
afterwards. The book is covered in the state the top-level message is prepared from, the message
is not from the manager, and the ether in existence fits in a word. Then the ether invariant holds
in the world the code starts in, with nothing unposted, and the manager's transient storage is
empty. -/
theorem rootStart_ether {S : List Bytes} {B : Nat} (fitsWord : B < 2 ^ 256)
    {input : TopLevel.Input} {f : Frame} {refund : Nat}
    (noGas : input.message.context.block.rules.stateGas = none)
    (coded : input.checkpoint.world.state.getCode manager = managerCode)
    (emptyTransient : input.checkpoint.world.transientStorage = .empty)
    (notManager : input.message.context.caller ≠ manager)
    (pays : input.message.transfersValue = false → input.message.context.value = 0)
    (total : FLe B input.checkpoint)
    (prepared : TopLevel.prepare input = .ok (.frame f.message f.checkpoint refund))
    {running : Frame.Running} (entry : enterWith f f.checkpoint = .run running)
    (covered : BlockEtherAt S input.checkpoint.world.state) :
    EtherState S 0 running.state.world 0 ∧ ∀ k, tload manager running.state.world k = 0 := by
  have contract : HoldsContractCode input.checkpoint.world manager := by
    change (input.checkpoint.world.state.getCode manager).size ≠ 0 ∧
      ¬ isValidDelegation (input.checkpoint.world.state.getCode manager)
    rw [coded]
    exact ⟨managerCode_size_ne, Owed.managerCode_not_designator⟩
  have keptPrepare := prepare_accountKept contract noGas prepared
  have totalAt : FLe B f.checkpoint := prepare_fle noGas total prepared
  obtain ⟨balancePrepare, _, callerPrepare, valuePrepare, transfersPrepare⟩ :=
    topPrepare_etherCuts noGas prepared manager managerCode_size_gt_designator
  have callerF : f.message.context.caller ≠ manager := by rw [callerPrepare]; exact notManager
  have paysF : f.message.transfersValue = false → f.message.context.value = 0 := by
    rw [transfersPrepare, valuePrepare]; exact pays
  have checkpointCode : (f.checkpoint.world.state.get manager).code.size ≠ 0 := by
    rw [show (f.checkpoint.world.state.get manager).code =
      (input.checkpoint.world.state.get manager).code from keptPrepare.code]
    exact contract.1
  have target := prepared_deposit_other checkpointCode prepared
  have transient : ∀ k, tload manager f.checkpoint.world k = 0 := fun k =>
    (keptPrepare.tload_eq k).trans (tload_of_emptyTransient manager emptyTransient k)
  have keptEntry := (enterWith_keeps_account manager f f.checkpoint
    (protected_of_code checkpointCode) target).1 running entry
  have enteredTotal : totalEther f.enteredWorld.state < 2 ^ 256 := by
    rw [totalEther_enteredWorld]; exact lt_of_le_of_lt totalAt fitsWord
  have incoming := transfer_balance_incoming (enterWith_running_world entry) enteredTotal
    callerF paysF
  have balanceEntered : bal f.enteredWorld.state manager = bal f.checkpoint.world.state manager :=
    congrArg U256.toNat (enteredWorld_balance manager f)
  have rise : bal input.checkpoint.world.state manager ≤ bal running.state.world.state manager := by
    rw [incoming, balanceEntered, balancePrepare]; exact Nat.le_add_right _ _
  obtain ⟨_, G, related, le⟩ := covered
  have words : ∀ k, sload manager f.checkpoint.world k =
      sload manager (stateWorld input.checkpoint.world.state) k := fun k => keptPrepare.sload_eq k
  have bookEq : book S f.checkpoint.world G 0 =
      book S (stateWorld input.checkpoint.world.state) G 0 :=
    book_drop words transient (fun x _ => tload_stateWorld_zero _ _) G 0
  have lockFacts : LockFactsOn S f.checkpoint.world := LockFactsOn.of_emptyTransient transient
  refine ⟨⟨lockFacts.of_words (.of_kept keptEntry), fun _ => rfl, G,
    relOn_words (.of_kept keptEntry) (relOn_sload words related), ?_⟩,
    fun k => (keptEntry.tload_eq k).trans (transient k)⟩
  rw [book_words (.of_kept keptEntry), bookEq, Int.cast_zero, Nat.cast_zero, add_zero, add_zero]
  have riseQ : (etherBalance (stateWorld input.checkpoint.world.state) : ℚ) ≤
      (etherBalance running.state.world : ℚ) := by
    exact_mod_cast rise
  linarith

/-- `rootStart_token` for a transaction's own call: the book is covered in the state the
transaction lands in. -/
theorem transactionStart_token {S : List Bytes} {c : Token} {ctx : BlockContext}
    (noGas : ctx.rules.stateGas = none) {state : State} {admitted : Transaction.Admitted}
    {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare ctx state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    {wCur : World} (covered : BlockTokenAt S c state wCur)
    (noFall : c.balance wCur manager ≤ c.balance execution.running.state.world manager) :
    TokenState S c 0 execution.running.state.world 0 ∧
      ∀ k, tload manager execution.running.state.world k = 0 := by
  obtain ⟨_, inputBlock, codeAtInput⟩ :=
    transaction_prepare_code managerCode_size_ne covered.1 prepares
  have wordsKept := transaction_prepare_storageUnchanged (a := manager)
    (by rw [covered.1]; exact managerCode_size_ne) prepares
  obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some entered
  exact rootStart_token (by rw [inputBlock]; exact noGas) codeAtInput
    (transaction_prepare_transient_empty prepares) framed entry
    (blockTokenAt_storage covered codeAtInput wordsKept) noFall

/-- `rootStart_ether` for a transaction's own call: the book is covered in the state the
transaction lands in, and the ether in existence once the transaction is prepared fits in a
word. -/
theorem transactionStart_ether {S : List Bytes} {ctx : BlockContext}
    (noGas : ctx.rules.stateGas = none) {state : State} {output : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {admitted : Transaction.Admitted}
    (admits : Transaction.admit ctx state output tx index = .ok admitted)
    {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare ctx state admitted tx = .ok prepared)
    (fitsWord : totalEther prepared.input.checkpoint.world.state < 2 ^ 256)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    (covered : BlockEtherAt S state) :
    EtherState S 0 execution.running.state.world 0 ∧
      ∀ k, tload manager execution.running.state.world k = 0 := by
  obtain ⟨_, inputBlock, codeAtInput⟩ :=
    transaction_prepare_code managerCode_size_ne covered.1 prepares
  obtain ⟨callerEq, transfers, _, balanceKept⟩ := transaction_prepare_etherCuts prepares
  have payer : admitted.sender ≠ manager :=
    sender_ne_of_code managerCode_size_gt_designator covered.1
      (transaction_admitted_sender_code admits)
  have wordsKept := transaction_prepare_storageUnchanged (a := manager)
    (by rw [covered.1]; exact managerCode_size_ne) prepares
  obtain ⟨running, entry, rfl⟩ := Frame.topLevelExecution?_eq_some entered
  exact rootStart_ether fitsWord (by rw [inputBlock]; exact noGas) codeAtInput
    (transaction_prepare_transient_empty prepares) (by rw [callerEq]; exact payer)
    (by rw [transfers]; intro h; cases h) (Nat.le_refl _) framed entry
    (blockEtherAt_storage_bal covered codeAtInput wordsKept
      (le_of_eq (by rw [balanceKept manager payer])))

/-! ## 5. Solvency where the next transaction's call starts -/

/-- **Solvency for a token where the next transaction's call starts, given honesty.** Under the
premises of `v4_solvent_given_honesty` through the history's last block: a block without state gas
is in progress on the history, its operations so far have run, the token is honest along what
they did, and its next transaction is prepared and its call enters code. If the manager's balance
has not fallen on the way to the world that code starts in, the manager is solvent there in the
token, for the listed holders and positions, whether or not the call then succeeds. -/
theorem v4_solvent_at_next_call_given_honesty {hist : History} (forks : UnderManagerForks hist)
    {c : Token} {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (honest : TokenHonest c hist (freshAt + 1) (hist.runs.length - 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {before : Body.InterimResult}
    (atEnd : before.state = hist.now.state)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx before ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (recorded : ∀ item ∈ everywhere (ran.executions.map executionDid), TokenRecorded S₀ c item)
    {left : Nat} {last : World}
    (falls : within manager c.addr (fun w => c.balance w manager) 0 (stateWorld hist.now.state)
      (ran.executions.map executionDid) = some (left, last))
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare ctx ran.final.state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    (noFall : c.balance last manager ≤ c.balance execution.running.state.world manager)
    {holders : Finset Address} {positions : Finset Pos}
    (listedIn : ∀ x ∈ listedPre c.addr holders positions, x ∈ S₀ ++ listed) :
    Solvent c execution.running.state.world holders positions := by
  obtain ⟨covered, -⟩ := v4_token_block_in_progress forks fresh honest seeds apart noGas atEnd
    executed rootsOK recorded falls
  obtain ⟨state, transient⟩ := transactionStart_token noGas prepares framed entered covered noFall
  exact state.coveredAt.solvent_of_count_zero (Int.le_refl 0) (transient countSlot) listedIn

/-- **Solvency in ether where the next transaction's call starts.** Under the premises of
`v4_solvent_ether_headline`: a block without state gas is in progress on the history, its
operations so far have run, none of them a reward, and its next transaction is admitted and
prepared and its call enters code. With the ether in existence fitting in a word throughout, the
manager is solvent in ether in the world that code starts in, for the listed holders and
positions, whether or not the call then succeeds. -/
theorem v4_solvent_at_next_call_ether {hist : History} (forks : UnderManagerForks hist)
    {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (fits : EtherFitsFrom hist (freshAt + 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {before : Body.InterimResult}
    (atEnd : before.state = hist.now.state)
    (noRewards : ∀ op ∈ ops, NotReward op)
    (budget : totalEther hist.now.state + (ops.map opW).sum < 2 ^ 256)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx before ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (hashed : HashedAmong S₀ (ran.executions.map executionDid))
    {output : BlockOutput} {tx : Jaune.Transaction} {index : Nat}
    {admitted : Transaction.Admitted}
    (admits : Transaction.admit ctx ran.final.state output tx index = .ok admitted)
    {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare ctx ran.final.state admitted tx = .ok prepared)
    (fitsWord : totalEther prepared.input.checkpoint.world.state < 2 ^ 256)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    {holders : Finset Address} {positions : Finset Pos}
    (listedIn : ∀ x ∈ listedPre 0 holders positions, x ∈ S₀ ++ listed) :
    SolventInEther execution.running.state.world holders positions := by
  obtain ⟨covered, -⟩ := v4_ether_block_in_progress forks fresh fits seeds apart noGas atEnd
    noRewards budget executed rootsOK hashed
  obtain ⟨state, transient⟩ :=
    transactionStart_ether noGas admits prepares fitsWord framed entered covered
  exact state.coveredAt.solvent_of_count_zero (Int.le_refl 0) (transient countSlot) listedIn

/-! ## 6. By the rules -/

/-- Along no code at all, the rules let the manager's balance fall nowhere. -/
theorem RulesOver.noFall_nil {B : RuleBook} {start finish : World}
    (rules : RulesOver B start [] finish) :
    B.token.balance start manager ≤ B.token.balance finish manager := by
  by_contra falls
  obtain ⟨made, used, _⟩ := rules.debitBy ⟨start, finish, none⟩
    (by simp only [movesOver, movesFrom, List.nil_append, List.mem_singleton])
    (Nat.lt_of_not_ge falls)
  cases used

/-- **The token invariant in a block in progress, by the rules.** Under the premises of
`v4_solvent_by_rules_headline` through the history's last block: operations of a block without
state gas have run from the state the history ends in, the rules hold along what they did, to a
world `finish`, and the seeds hold what the manager hashed in the history and in them. Then the
book is covered in the state they end in, against the manager's balance in `finish`, the token
invariant holds along the calls they made, and no allowance from the manager stands in
`finish`. -/
theorem v4_token_block_in_progress_by_rules {hist : History} (forks : UnderManagerForks hist)
    {B : RuleBook} {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (obeys : ObeysRules B hist freshAt (hist.runs.length - 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {before : Body.InterimResult}
    (atEnd : before.state = hist.now.state)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx before ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (hashed : HashedAmong S₀ (ran.executions.map executionDid))
    {finish : World}
    (rules : RulesOver B (stateWorld hist.now.state) (ran.executions.map executionDid) finish) :
    BlockTokenAt (S₀ ++ listed) B.token ran.final.state finish ∧
      TokenAlong (S₀ ++ listed) B.token 0 (ran.executions.map executionDid) ∧
      ∀ spender, B.allowance finish manager spender = 0 := by
  obtain ⟨inHist, freshState⟩ := fresh
  have fresh' : FreshAtBlockEnd hist freshAt := ⟨inHist, freshState⟩
  have honest : TokenHonest B.token hist (freshAt + 1) (hist.runs.length - 1) :=
    rulesGiveHonesty_native hist forks B freshAt _ fresh' obeys
  have zeroLast := (rules_allowance_zero forks fresh' obeys (hist.runs.length - 1) (by omega)
    (by omega) (Nat.le_refl _)).1
  rw [isHistory_last_post hist.isHistory (by omega)] at zeroLast
  have codeNow := (blockTokenAt_historyEnd forks fresh' honest seeds apart (listed := listed)).1
  cases ran with
  | mk records final =>
    obtain ⟨_, callsOK⟩ := body_everyCallOK noGas executed (by rw [atEnd]; exact codeNow)
      rootsOK B.token.addr
    obtain ⟨⟨last, falls, endLe⟩, zeroEnd, answered⟩ :=
      rulesGiveHonesty_over rules callsOK zeroLast
    obtain ⟨⟨code, G, related, le⟩, along⟩ := v4_token_block_in_progress forks fresh' honest
      seeds apart noGas atEnd executed rootsOK
      (fun item seen => ⟨hashed item seen, fun call inside after eq => by
        subst eq
        exact answered call inside after seen⟩) falls
    refine ⟨⟨code, G, related, le_trans le ?_⟩, along, zeroEnd⟩
    exact_mod_cast endLe

/-- **The token invariant where the next transaction's call starts, by the rules.** Under the
premises of `v4_solvent_by_rules_headline` through the history's last block: a block without state
gas is in progress on the history, the rules hold along what its operations so far did, to the
state they end in, its next transaction is prepared and its call enters code, and the rules hold
from that state to the world the code starts in. Then the token invariant holds in that world
with nothing unposted, the manager's transient storage is empty there, and no allowance from the
manager stands there: whether or not the call then succeeds. -/
theorem v4_token_at_next_call_by_rules {hist : History} (forks : UnderManagerForks hist)
    {B : RuleBook} {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (obeys : ObeysRules B hist freshAt (hist.runs.length - 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {before : Body.InterimResult}
    (atEnd : before.state = hist.now.state)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx before ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (hashed : HashedAmong S₀ (ran.executions.map executionDid))
    (rules : RulesOver B (stateWorld hist.now.state) (ran.executions.map executionDid)
      (stateWorld ran.final.state))
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare ctx ran.final.state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    (rulesToCall : RulesOver B (stateWorld ran.final.state) [] execution.running.state.world) :
    TokenState (S₀ ++ listed) B.token 0 execution.running.state.world 0 ∧
      (∀ k, tload manager execution.running.state.world k = 0) ∧
      ∀ spender, B.allowance execution.running.state.world manager spender = 0 := by
  obtain ⟨covered, -, zeroLanding⟩ := v4_token_block_in_progress_by_rules forks fresh obeys seeds
    apart noGas atEnd executed rootsOK hashed rules (listed := listed)
  obtain ⟨state, transient⟩ := transactionStart_token noGas prepares framed entered covered
    rulesToCall.noFall_nil
  exact ⟨state, transient, (rulesGiveHonesty_over rulesToCall
    (fun _ _ _ member => by simp only [everywhere, List.not_mem_nil] at member) zeroLanding).2.1⟩

/-- **Solvency for a token where the next transaction's call starts, by the rules**: under the
premises of `v4_token_at_next_call_by_rules`, the manager is solvent in the token in the world
the call's code starts in, for the listed holders and positions, whether or not the call then
succeeds. -/
theorem v4_solvent_at_next_call_by_rules {hist : History} (forks : UnderManagerForks hist)
    {B : RuleBook} {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (obeys : ObeysRules B hist freshAt (hist.runs.length - 1))
    {S₀ listed : List Bytes} (seeds : ∀ x ∈ managerHashed hist, x ∈ S₀)
    (apart : PreApart (S₀ ++ listed ++ constantPres))
    {ctx : BlockContext} (noGas : ctx.rules.stateGas = none)
    {ops : List BodyOperation} {before : Body.InterimResult}
    (atEnd : before.state = hist.now.state)
    {ran : Body.RecordedResult} (executed : Body.runRecorded ctx before ops = .ok ran)
    (rootsOK : ∀ root ∈ ran.executions, RootEntry root)
    (hashed : HashedAmong S₀ (ran.executions.map executionDid))
    (rules : RulesOver B (stateWorld hist.now.state) (ran.executions.map executionDid)
      (stateWorld ran.final.state))
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (prepares : Transaction.prepare ctx ran.final.state admitted tx = .ok prepared)
    {f : Frame} {refund : Nat}
    (framed : TopLevel.prepare prepared.input = .ok (.frame f.message f.checkpoint refund))
    {execution : TopLevel.Execution} (entered : f.topLevelExecution? = some execution)
    (rulesToCall : RulesOver B (stateWorld ran.final.state) [] execution.running.state.world)
    {holders : Finset Address} {positions : Finset Pos}
    (listedIn : ∀ x ∈ listedPre B.token.addr holders positions, x ∈ S₀ ++ listed) :
    Solvent B.token execution.running.state.world holders positions := by
  obtain ⟨state, transient, -⟩ := v4_token_at_next_call_by_rules forks fresh obeys seeds apart
    noGas atEnd executed rootsOK hashed rules prepares framed entered rulesToCall
  exact state.coveredAt.solvent_of_count_zero (Int.le_refl 0) (transient countSlot) listedIn

end Blanc.V4.Headline
