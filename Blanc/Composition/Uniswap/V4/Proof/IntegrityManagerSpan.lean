import Blanc.Chain.TriedCallSites
import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerSide
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinTx
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinRecord
import Blanc.Uniswap.V4.Proof.SolvencyInProgressCall
import Blanc.Uniswap.V4.Proof.SolvencyByRulesCallProof
import Blanc.Chain.RecipientsFacts

/-!
# C3a over the withdrawal's block (goal `blanc-uniswap-line-v1`, D14 unit C3)

`managerCallbackInSpanStatement`: in what the block in progress did before the withdrawal and in
what the withdrawal tried, the manager calls `unlockCallback` only on the sender of the `unlock`
it serves. The block's earlier top-level calls are read as in `managerCallbackStatement`, through
`frame_callsBackToUnlocker`; the withdrawal's own call through what it tried
(`frame_triedCallsBackToUnlocker`, by `tried_call_site`), with what `keeping` prunes lifted by
`mem_everywhere_keeping`.

The entry facts of the block's top-level calls: the manager's code where the history ends
(`managerCode_now`) carried over the block's recorded run (`landing_rootCode`); entered states and
short call data from Jaune's recorded-run lemmas; for the transaction's own call, from its
admission and preparation (`execution_rootEntry`, `transactionStart_rootCode`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
  Blanc.Lift.UniswapV4.PoolManager

/-! ## The frames' entry facts -/

/-- At every node of the spine of a frame with the entry facts, the memory potential is below
`2^63`: the spine's visits are among the frame's, whose memory potential is bounded by the
frame's entered state. -/
theorem entryFacts_spine_memPotential {F : Frame.Run.Node} (facts : FrameEntryFacts F) :
    ∀ z ∈ Frame.Run.spine F.run, Machine.memoryPotential z.start.state.machine < 2 ^ 63 := by
  intro z inSpine
  obtain ⟨i, found⟩ := List.mem_iff_getElem?.mp inSpine
  have inOffsets : i < (spinePos F.run).length := by
    rw [spinePos_length]
    exact (List.getElem?_eq_some_iff.mp found).1
  have visited : spineVisit z [] true true [] i ∈ Frame.Run.visits F.run :=
    List.mem_filterMap.mpr ⟨.visit (spineVisit z [] true true [] i),
      List.mem_of_getElem? (spine_events F.run [] true true [] 0 i z _ found
        (List.getElem?_eq_getElem inOffsets)).1, rfl⟩
  exact Nat.lt_of_le_of_lt (Frame.Run.visits_memoryPotential_le F.run facts.noStateGas visited)
    (Blanc.Chain.entered_memoryPotential_lt facts.entered)

/-- **C3a over what a frame tried.** In what a frame with the entry facts tried, kept or not, a
call the manager's code makes with `unlockCallback`'s selector is made by a manager frame entered
with `unlock`, to that frame's sender. -/
theorem frame_triedCallsBackToUnlocker {F : Frame.Run.Node} (facts : FrameEntryFacts F) :
    ManagerCallsBackToUnlocker (tried F.run) := by
  intro made inside after hm ctx hc hrec _ hsel
  obtain ⟨G, w, sp, hG, hw, hsp, hcaller, hmsg⟩ :=
    tried_call_site (P := FrameEntryFacts)
      (fun run hP hw hs hen => hP.childAt hw run hs hen) F facts made inside after hm
  rw [hcaller, Option.some.injEq] at hc
  subst hc
  have wctx : w.start.context = G.start.context := spine_context G.run w hw
  have grec : G.start.context.recipient = manager := by rw [← wctx]; exact hrec
  rw [hmsg] at hsel ⊢
  obtain ⟨hword, hto⟩ := managerFrame_callback_spawn (hG.executes grec) hG.entered.pc
    hG.entered.stack hG.noStateGas (entryFacts_spine_memPotential hG) hw hsp hsel
  rw [wctx]
  refine ⟨?_, hto⟩
  rw [← managerSelectorWord_toNat, hword, unlockSelectorW_toNat]

/-! ## The block in progress -/

/-- **The manager's code where the history ends**, from the manager fresh at the end of block
`freshAt`. -/
theorem managerCode_now {hist : History} (forks : UnderManagerForks hist) {freshAt : Nat}
    (fresh : FreshAtBlockEnd hist freshAt) : hist.now.state.getCode manager = managerCode := by
  have inHist : freshAt < hist.runs.length := fresh.1
  have last := (managerCodeFromFresh forks fresh (hist.runs.length - 1) (by omega) (by omega)).1
  rw [isHistory_last_post hist.isHistory (by omega)] at last
  exact last

/-- **The manager's code in the block in progress**: in place where the block's next transaction
lands, and found by each of the block's top-level calls so far. -/
theorem landing_rootCode {hist : History} (forks : UnderManagerForks hist) {freshAt : Nat}
    (fresh : FreshAtBlockEnd hist freshAt) (landing : BlockInProgress hist) :
    landing.state.getCode manager = managerCode ∧
      ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
        RootCodeAt root manager managerCode := by
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have joined := runRecorded_joined landing.preRan landing.txsRan
  obtain ⟨finalCode, seen⟩ := carryBody (At := fun state => state.getCode manager = managerCode)
    (Seen := fun root => RootCodeAt root manager managerCode)
    (fun accepted code => by
      have atRoot : ∀ root, _ → RootCodeAt root manager managerCode := fun root entered =>
        stepRun_root_code managerCode_size_ne Owed.managerCode_not_designator noGas code accepted
          entered
      refine ⟨(stepRun_code_noDeletion managerCode_size_ne Owed.managerCode_not_designator noGas
        code accepted fun root entered _ inRoot recipient =>
          (code_in_root (atRoot root entered) inRoot (beq_iff_eq.mpr recipient)).2.1).1, atRoot⟩)
    joined (managerCode_now forks fresh)
  refine ⟨finalCode, fun root member => seen root ?_⟩
  rw [← executions_joined] at member
  exact member

/-- What preparing a transaction gives its top-level input: its call runs its recipient's own
code, and its call data is no longer than the transaction's. -/
theorem transactionPrepare_input {block : BlockContext} {σ : State} {adm : Transaction.Admitted}
    {tx : Jaune.Transaction} {prep : Transaction.Prepared}
    (hp : Transaction.prepare block σ adm tx = .ok prep) :
    InputCodeOK prep.input ∧ prep.input.message.context.calldata.length ≤ tx.data.length := by
  unfold Transaction.prepare at hp
  obtain ⟨st, _, hp⟩ := Except.bind_eq_ok hp
  cases target : tx.type.to? <;> simp only [target, pure, Except.pure] at hp <;> cases hp
  · exact ⟨fun hk => (by cases hk), Nat.zero_le _⟩
  · exact ⟨fun _ => ⟨rfl, rfl⟩, Nat.le_refl _⟩

/-- **The transaction's own call enters as `RootEntry` says**: entered, with call data shorter
than `2^63` bytes and its recipient in order. -/
theorem execution_rootEntry {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (admits : AdmittedNext landing tx admitted) (run : IsRunAs landing tx admitted execution) :
    RootEntry execution := by
  obtain ⟨prep, f, prepares, entry⟩ := run
  obtain ⟨-, entered, ctx, -⟩ := Lp.entered_of_prepares admits landing.gasLimit_lt prepares entry
  obtain ⟨hp, refund, framed⟩ := prepares
  obtain ⟨codeOK, short⟩ := transactionPrepare_input hp
  obtain ⟨hd, hg⟩ := Transaction.admit_bounds admits
  have cap := landing.gasLimit_lt
  have hi := Transaction.prepare_fresh hp (by omega) (by omega)
  obtain ⟨hdata, -⟩ := TopLevel.prepare_fresh hi.1 framed
  refine ⟨entered, ?_, ?_⟩
  · rw [ctx, hdata]
    omega
  · obtain ⟨running, he, rfl⟩ := Frame.topLevelExecution?_eq_some entry
    exact enterWith_recipientOK (prepare_ok framed codeOK) he

/-! ## C3a over the withdrawal's block -/

/-- A list of top-level calls each made with no caller: none of them is made by the manager's
code, and the calls inside each are those of a frame with the entry facts. -/
private theorem rootCallsBack {root : TopLevel.Execution}
    (facts : FrameEntryFacts ⟨root.running, root.outcome, root.run⟩) :
    ManagerCallsBackToUnlocker [executionDid root] := by
  intro made inside after hm
  simp only [executionDid, everywhere, List.append_nil] at hm
  rcases List.mem_cons.mp hm with h | hin
  · cases h
    intro ctx hc
    cases hc
  · by_cases hsucc : succeeded root.settled = true
    · rw [ite_eq_left hsucc] at hin
      exact frame_callsBackToUnlocker facts made inside after hin
    · rw [ite_eq_right hsucc, everywhere] at hin
      cases hin

/-- **C3a over the withdrawal's block, proved.** -/
theorem managerCallbackInSpanStatement : ManagerCallbackInSpanStatement := by
  intro _ hist freshAt _ _ _ _ landing tx admitted execution forks read sends run
  have fresh : FreshAtBlockEnd hist freshAt := read.1.1.1
  obtain ⟨landingCode, rootsCode⟩ := landing_rootCode forks fresh landing
  have entered : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      root.running.Entered := by
    intro root member
    obtain ⟨record, hrec, entry⟩ := List.mem_filterMap.mp
      (show root ∈ (⟨landing.pre.records ++ landing.txs.records, landing.txs.final⟩ :
        Body.RecordedResult).executions by rw [executions_joined]; exact member)
    rcases List.mem_append.mp hrec with inPre | inTxs
    · exact Body.runRecorded_preExecution_entered landing.gasLimit_lt landing.preRan record inPre
        root entry
    · exact Body.runRecorded_transactionOperations_entered landing.gasLimit_lt landing.earlier
        landing.txsRan record inTxs root entry
  have short : ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      root.running.context.calldata.length < 2 ^ 63 := by
    intro root member
    obtain ⟨record, hrec, entry⟩ := List.mem_filterMap.mp
      (show root ∈ (⟨landing.pre.records ++ landing.txs.records, landing.txs.final⟩ :
        Body.RecordedResult).executions by rw [executions_joined]; exact member)
    rcases List.mem_append.mp hrec with inPre | inTxs
    · exact Body.runRecorded_preExecution_calldata_length_lt_two_pow_63 landing.gasLimit_lt
        landing.preRan record inPre root entry
    · exact Body.runRecorded_transactionOperations_calldata_length_lt_two_pow_63
        landing.gasLimit_lt landing.earlier landing.txsRan record inTxs root entry
  have rootsOK := Lp.rootsOK_of_landing landing entered short
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have executionFacts : FrameEntryFacts ⟨execution.running, execution.outcome, execution.run⟩ := by
    obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := run
    exact (execution_rootEntry sends.2.2.1 ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩).facts
      (transactionStart_rootCode noGas landingCode hp framed entry).1
  intro made inside after hm
  rcases mem_everywhere_append.mp hm with inSoFar | inAttempt
  · obtain ⟨root, member, inRoot⟩ := mem_everywhere_executions inSoFar
    exact rootCallsBack ((rootsOK root member).facts (rootsCode root member)) made inside after
      inRoot
  · rw [attempt, CallMade.attempt, everywhere, everywhere, List.append_nil] at inAttempt
    rcases List.mem_cons.mp inAttempt with h | inKept
    · cases h
      intro ctx hc
      cases hc
    · obtain ⟨inside', inTried⟩ := mem_everywhere_keeping Lp.Ours _ inKept
      exact frame_triedCallsBackToUnlocker executionFacts made inside' after inTried

end Blanc.V4.Proof
