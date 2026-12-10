import Blanc.Chain.History

/-!
# Facts about Jaune's frame-run views, faults in kept blocks, and transaction settlement

General facts about Jaune's records that the history-level induction reads (goal
`blanc-uniswap-line-v1`, unit hist-a), each first stated as a proposition (`…Statement`) and then
proved. Nothing here names a contract.

* **J5** (`Frame.Run.events_subtree_contiguous`). In `Frame.Run.events t`, the events of a frame
  are contiguous: after a frame-start visit `v` come exactly the events of `v`'s own frame run
  (`Frame.Run.eventsFrom v.node.run …`), every one of them on a path extending `v.path`, and the
  next event, if any, is the return boundary `.exit c` of the call site `c` that spawned the
  frame (whose path is `v.path` without its last index, so it does not extend `v.path`).
* **J6** (`Frame.Run.events_exit_head`). Every return boundary `.exit c` of `events t` is emitted
  after a call that ran code: `c`'s first transition is `callRan` or `callRanEnd`.
* **J7** (no fault in a kept block). Every root of a kept block's run ends without a fault, and so
  does every node of its run.
* **J8** (`settleRun`'s sub-steps). The last settlement sub-step of a kept block's transaction, as
  `Blanc.Chain.txPoints` computes it from the run's record, is the transaction's resulting state.
-/

namespace Blanc.Chain

open Jaune

/-! ## Statements -/

/-- The path of an event: a visit's own, a return boundary's caller's. -/
def eventPath : Frame.Run.Event → List Nat
  | .visit v => v.path
  | .exit c => c.path

/-- **J5.** The events after a frame-start visit `v` are `v`'s own frame's events, all on paths
extending `v.path`, followed by the matching return boundary (or the end, for the root). -/
def SubtreeContiguousStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit) (t : Frame.Run r (.exit out))
    (pre post : List Frame.Run.Event) (v : Frame.Run.Visit),
    Frame.Run.events t = pre ++ .visit v :: post → v.frameStart = true →
      ∃ inside after, post = inside ++ after ∧
        Frame.Run.eventsFrom v.node.run v.path v.kept true v.enclosing 0 = .visit v :: inside ∧
        (∀ e ∈ inside, v.path <+: eventPath e) ∧
        (after = [] ∨ ∃ c rest i, after = .exit c :: rest ∧ v.path = c.path ++ [i])

/-- **J6.** A return boundary follows a call that ran code. -/
def ExitHeadStatement : Prop :=
  ∀ (r : Frame.Running) (out : Except Fault Frame.Exit) (t : Frame.Run r (.exit out))
    (c : Frame.Run.Visit), Frame.Run.Event.exit c ∈ Frame.Run.events t →
      (∃ f cr raw pc s, c.node.head = .callRan f cr raw pc s) ∨
        (∃ f cr raw o, c.node.head = .callRanEnd f cr raw o)

/-- **J7.** No root of a kept block faults, and no node of its run does. -/
def KeptFaultFreeStatement : Prop :=
  ∀ {cfg : ChainConfig} (r : Block.Run cfg) (root : TopLevel.Execution), root ∈ r.body.executions →
    (∃ e, root.outcome = .ok e) ∧ ∀ v ∈ Frame.Run.visits root.run, ∃ e, v.node.exit = .ok e

/-- The state after the last settlement sub-step, as `txPoints` computes the sub-steps. -/
def txSettledState (run : Transaction.Result) : State :=
  let block := run.entry.message.context.block
  let effects := run.messageResult.settlement run.entry
  let s1 := effects.state.addBalance run.sender
    (run.gasSettlement.gasLeft * run.effectiveGasPrice).toU256
  let s2 := s1.addBalance block.coinbase
    (run.gasSettlement.gasUsed * (run.effectiveGasPrice - block.baseFeePerGas)).toU256
  let s3 := (effects.accountsToDelete.toList.scanl (selfDestructStep block.rules) s2).getLast?.getD s2
  (effects.touchedAccounts.toList.scanl (sweepStep block.rules) s3).getLast?.getD s3

/-- **J8.** The settlement sub-steps the history records end at the transaction's state. -/
def SettleStepsStatement : Prop :=
  ∀ {cfg : ChainConfig} (r : Block.Run cfg) (run : Transaction.Result),
    Body.OperationResult.transaction run ∈ r.body.operationResults →
    txSettledState run = run.state

/-! ## J8 -/

theorem prepare_sender_price {block : BlockContext} {st : State} {admitted : Transaction.Admitted}
    {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (h : Transaction.prepare block st admitted tx = .ok prepared) :
    prepared.sender = admitted.sender ∧ prepared.effectiveGasPrice = admitted.effectiveGasPrice := by
  unfold Transaction.prepare at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  exact ⟨rfl, rfl⟩

theorem scanl_getLast? {α β : Type} (f : β → α → β) (b : β) (l : List α) :
    (l.scanl f b).getLast? = some (l.foldl f b) := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    rw [List.scanl_cons, List.foldl_cons]
    cases hs : xs.scanl f (f b x) with
    | nil => exact absurd hs List.scanl_ne_nil
    | cons y ys =>
      rw [List.getLast?_cons_cons, ← hs, ih]

theorem scanl_getLast {α β : Type} (f : β → α → β) (b : β) (l : List α) :
    (l.scanl f b).getLast?.getD b = l.foldl f b := by
  rw [scanl_getLast?]
  rfl

theorem settleSelfDestructs_eq (rules : ForkRules) (l : List Address) (st : State) :
    l.foldl (selfDestructStep rules) st = settleSelfDestructs rules l st := by
  unfold settleSelfDestructs selfDestructStep
  cases rules.stateGas <;> rfl

theorem sweepTouched_eq (rules : ForkRules) (l : List Address) (st : State) :
    l.foldl (sweepStep rules) st = sweepTouchedAccounts rules l st := by
  unfold sweepTouchedAccounts sweepStep
  cases rules.settlement.touchedSweep
  · simp only [Bool.false_eq_true, ↓reduceIte]
    induction l generalizing st with
    | nil => rfl
    | cons x xs ih => exact ih st
  · rfl

/-- The settlement sub-steps of a transaction run end at its state. -/
theorem txSettledState_of_run {block : BlockContext} {st : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {out : BlockOutput}
    (h : Transaction.run block st bout tx index = .ok (run, out)) : txSettledState run = run.state := by
  unfold Transaction.run at h
  obtain ⟨admitted, -, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hprep, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, -, h⟩ := Except.bind_eq_ok h
  have hstate := Transaction.settle_state admitted prepared tx index message h
  obtain ⟨hsender, hprice⟩ := prepare_sender_price hprep
  have hrec : run.entry = prepared.input ∧ run.messageResult = message ∧ run.sender = admitted.sender ∧
      run.effectiveGasPrice = admitted.effectiveGasPrice := by
    unfold Transaction.settle at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨he, hm, hs, hp⟩ := hrec
  rw [hstate]
  unfold txSettledState
  rw [he, hm, hs, hp, ← hsender, ← hprice]
  dsimp only
  rw [scanl_getLast, scanl_getLast, settleSelfDestructs_eq, sweepTouched_eq]

theorem body_run_records {block : BlockContext} {p : Jaune.Body.InterimResult} {ops : List BodyOperation}
    {records : List Body.OperationResult} {final : Jaune.Body.InterimResult}
    (h : Body.runRecorded block p ops = .ok ⟨records, final⟩) :
    ∀ rec ∈ records, ∃ q op next, Body.stepRecorded block q op = .ok (rec, next) := by
  induction ops generalizing p records with
  | nil =>
    unfold Body.runRecorded at h
    cases h
    intro rec hr
    cases hr
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨record, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨records', final'⟩, hrest, h⟩ := Except.bind_eq_ok h
    cases h
    intro rec hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨p, op, next, hstep⟩
    · exact ih hrest rec hr

theorem stepRun_transaction {block : BlockContext} {q : Jaune.Body.InterimResult} {op : BodyOperation}
    {run : Transaction.Result} {next : Jaune.Body.InterimResult}
    (h : Body.stepRecorded block q op = .ok (.transaction run, next)) :
    ∃ st bout tx index out, Transaction.run block st bout tx index = .ok (run, out) := by
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨r, bo⟩, hr, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨_, _, _, _, _, hr⟩
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
  | withdrawals ws index => simp only [Body.stepRecorded, Body.stepWith] at h; cases h
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
  | requestCall type address index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
  | rewards c m cr => simp only [Body.stepRecorded, Body.stepWith] at h; cases h
  | buildAccessList => simp only [Body.stepRecorded, Body.stepWith] at h; cases h
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h

/-- **J8.** -/
theorem settle_steps : SettleStepsStatement := by
  intro _ kb run hmem
  have hex := kb.run_eq
  unfold Block.runBodyRecorded at hex
  obtain ⟨decoded, -, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨⟨ops, final⟩, hbody, hex⟩ := Except.bind_eq_ok hex
  rw [← Except.ok.inj hex] at hmem
  obtain ⟨q, op, next, hstep⟩ := body_run_records hbody _ hmem
  obtain ⟨_, _, _, _, _, hrun⟩ := stepRun_transaction hstep
  exact txSettledState_of_run hrun

/-! ## J6 -/

/-- The shape J6 asserts of a return boundary's caller. -/
def ExitShape (c : Frame.Run.Visit) : Prop :=
  (∃ f cr raw pc s, c.node.head = .callRan f cr raw pc s) ∨
    (∃ f cr raw o, c.node.head = .callRanEnd f cr raw o)

theorem eventsFrom_exit_head {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) :
    ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat) (c : Frame.Run.Visit),
      Frame.Run.Event.exit c ∈ Frame.Run.eventsFrom t path kept fs enc counter → ExitShape c := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat)
      (c : Frame.Run.Visit), Frame.Run.Event.exit c ∈ Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter →
      ExitShape c from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he path kept fs enc counter c hc
    cases he
    rw [Frame.Run.eventsFrom] at hc
    simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self] at hc
  | next hs rest ih =>
    intro out he path kept fs enc counter c hc
    subst he
    rw [Frame.Run.eventsFrom] at hc
    rcases List.mem_cons.mp hc with hc | hc
    · cases hc
    · exact ih out rfl _ _ _ _ _ c hc
  | callDone hs he' hr rest ih =>
    intro out he path kept fs enc counter c hc
    subst he
    rw [Frame.Run.eventsFrom] at hc
    rcases List.mem_cons.mp hc with hc | hc
    · cases hc
    · exact ih out rfl _ _ _ _ _ c hc
  | callRan hs he' child hr rest ihc ih =>
    intro out he path kept fs enc counter c hc
    subst he
    rw [Frame.Run.eventsFrom] at hc
    rcases List.mem_cons.mp hc with hc | hc
    · cases hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact ihc _ rfl _ _ _ _ _ c hc
      · rcases List.mem_cons.mp hc with hc | hc
        · cases hc
          exact .inl ⟨_, _, _, _, _, rfl⟩
        · exact ih out rfl _ _ _ _ _ c hc
  | callDoneEnd hs he' hr =>
    intro out he path kept fs enc counter c hc
    cases he
    rw [Frame.Run.eventsFrom] at hc
    simp only [List.mem_cons, reduceCtorEq, List.not_mem_nil, or_self] at hc
  | callRanEnd hs he' child hr ihc =>
    intro out he path kept fs enc counter c hc
    cases he
    rw [Frame.Run.eventsFrom] at hc
    rcases List.mem_cons.mp hc with hc | hc
    · cases hc
    · rcases List.mem_append.mp hc with hc | hc
      · exact ihc _ rfl _ _ _ _ _ c hc
      · rcases List.mem_singleton.mp hc with hc
        cases hc
        exact .inr ⟨_, _, _, _, rfl⟩

/-- **J6.** -/
theorem exit_head : ExitHeadStatement :=
  fun _ _ t c hc => eventsFrom_exit_head t [] true true [] 0 c hc

/-! ## J7 -/

/-- In a run whose outcome is not a fault, no node's outcome is a fault. -/
theorem eventsFrom_visits_ok {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hout : ∃ e, out = .ok e) :
    ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat) (v : Frame.Run.Visit),
      Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept fs enc counter → ∃ e, v.node.exit = .ok e := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), (∃ x, out = .ok x) → ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext)
      (counter : Nat) (v : Frame.Run.Visit),
      Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter →
      ∃ x, v.node.exit = .ok x from aux t out rfl hout
  have raw_ok : ∀ {rules : ForkRules} {f : Frame} {p : Pending} {raw : Except Fault Frame.Exit} {x},
      resumeCaller rules f p (raw >>= settle f) = x → (∀ fault, x ≠ .error (.error fault)) →
      ∃ e, raw = .ok e := by
    intro rules f p raw x hx hne
    cases raw with
    | error fault => exact absurd hx.symm (hne fault)
    | ok e => exact ⟨e, rfl⟩
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he hout path kept fs enc counter v hv
    cases he
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_singleton.mp hv with hv
    cases hv
    exact hout
  | next hs rest ih =>
    intro out he hout path kept fs enc counter v hv
    subst he
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact hout
    · exact ih out rfl hout _ _ _ _ _ v hv
  | callDone hs he' hr rest ih =>
    intro out he hout path kept fs enc counter v hv
    subst he
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact hout
    · exact ih out rfl hout _ _ _ _ _ v hv
  | callRan hs he' child hr rest ihc ih =>
    intro out he hout path kept fs enc counter v hv
    subst he
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact hout
    · rcases List.mem_append.mp hv with hv | hv
      · exact ihc _ rfl (raw_ok hr (fun _ h => nomatch h)) _ _ _ _ _ v hv
      · rcases List.mem_cons.mp hv with hv | hv
        · cases hv
        · exact ih out rfl hout _ _ _ _ _ v hv
  | callDoneEnd hs he' hr =>
    intro out he hout path kept fs enc counter v hv
    cases he
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_singleton.mp hv with hv
    cases hv
    exact hout
  | callRanEnd hs he' child hr ihc =>
    intro out he hout path kept fs enc counter v hv
    cases he
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv; exact hout
    · rcases List.mem_append.mp hv with hv | hv
      · refine ihc _ rfl (raw_ok hr ?_) _ _ _ _ _ v hv
        intro fault hc
        obtain ⟨x, hx⟩ := hout
        cases hc
        cases hx
      · rcases List.mem_singleton.mp hv with hv
        cases hv

/-- The top-level input of a recorded body root uses the body's block context. -/
theorem stepRun_root_with_block {block : BlockContext} {q : Jaune.Body.InterimResult} {op : BodyOperation}
    {rec : Body.OperationResult} {next : Jaune.Body.InterimResult} {root : TopLevel.Execution}
    (h : Body.stepRecorded block q op = .ok (rec, next)) (hr : rec.execution? = some root) :
    ∃ input run, TopLevel.run input = .ok run ∧ run.execution? = some root ∧
      input.message.context.block = block := by
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨trun, bo⟩, htr, h⟩ := Except.bind_eq_ok h
    cases h
    refine ⟨_, _, (Transaction.run_messageExecutions htr).1, hr, ?_⟩
    unfold Transaction.run at htr
    obtain ⟨_, _, htr⟩ := Except.bind_eq_ok htr
    obtain ⟨prepared, hp, htr⟩ := Except.bind_eq_ok htr
    obtain ⟨_, _, htr⟩ := Except.bind_eq_ok htr
    unfold Transaction.settle at htr
    obtain ⟨_, _, htr⟩ := Except.bind_eq_ok htr
    cases htr
    unfold Transaction.prepare at hp
    obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
    cases hp
    rfl
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    have hsr' := Except.mapError_eq_ok_iff.mp hsr
    unfold SystemCall.run at hsr'
    obtain ⟨run, hrun, hsr'⟩ := Except.bind_eq_ok hsr'
    obtain ⟨_, _, hsr'⟩ := Except.bind_eq_ok hsr'
    cases hsr'
    exact ⟨_, _, hrun, hr, rfl⟩
  | requestCall type address index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    unfold SystemCall.runChecked at hsr
    dsimp only at hsr
    split at hsr
    · cases hsr
    · obtain ⟨sr2, hsr2, hfin⟩ := Except.bind_eq_ok hsr
      have hsr3 := Except.mapError_eq_ok_iff.mp hsr2
      unfold SystemCall.run at hsr3
      obtain ⟨run, hrun, hsr3⟩ := Except.bind_eq_ok hsr3
      obtain ⟨_, _, hsr3⟩ := Except.bind_eq_ok hsr3
      cases hsr3
      split at hfin
      · cases hfin
      · cases hfin
        exact ⟨_, _, hrun, hr, rfl⟩
  | withdrawals ws index => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; cases hr
  | rewards c m cr => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | buildAccessList => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; cases hr

theorem stepRun_root {block : BlockContext} {q : Jaune.Body.InterimResult} {op : BodyOperation}
    {rec : Body.OperationResult} {next : Jaune.Body.InterimResult} {root : TopLevel.Execution}
    (h : Body.stepRecorded block q op = .ok (rec, next)) (hr : rec.execution? = some root) :
    ∃ input run, TopLevel.run input = .ok run ∧ run.execution? = some root := by
  obtain ⟨input, run, hrun, hroot, _⟩ := stepRun_root_with_block h hr
  exact ⟨input, run, hrun, hroot⟩

/-- **J7.** -/
theorem kept_fault_free : KeptFaultFreeStatement := by
  intro _ kb root hmem
  have hex := kb.run_eq
  unfold Block.runBodyRecorded at hex
  obtain ⟨decoded, -, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨⟨ops, final⟩, hbody, hex⟩ := Except.bind_eq_ok hex
  unfold Block.BodyRecord.executions at hmem
  rw [← Except.ok.inj hex] at hmem
  obtain ⟨rec, hrec, hroot⟩ := List.mem_filterMap.mp hmem
  obtain ⟨q, op, next, hstep⟩ := body_run_records hbody _ hrec
  obtain ⟨input, run, hrun, hentry⟩ := stepRun_root hstep hroot
  obtain ⟨top, refund, -, hsettled⟩ := TopLevel.run_execution_settled hrun hentry
  have hout : ∃ e, root.outcome = .ok e := by
    unfold TopLevel.Execution.settled at hsettled
    obtain ⟨e, he, -⟩ := Except.bind_eq_ok hsettled
    exact ⟨e, he⟩
  refine ⟨hout, fun v hv => ?_⟩
  obtain ⟨ev, hev, hvis⟩ := List.mem_filterMap.mp hv
  cases ev with
  | visit w =>
    cases hvis
    exact eventsFrom_visits_ok root.run hout [] true true [] 0 v hev
  | exit c => cases hvis

/-! ## J5 -/

theorem split_cons {α : Type} {a x : α} {L pre post : List α} (h : pre ++ x :: post = a :: L) :
    (pre = [] ∧ x = a ∧ post = L) ∨ ∃ pre', pre = a :: pre' ∧ pre' ++ x :: post = L := by
  cases pre with
  | nil =>
    left
    rw [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1, h.2⟩
  | cons b pre' =>
    right
    rw [List.cons_append, List.cons.injEq] at h
    exact ⟨pre', by rw [h.1], h.2⟩

theorem split_append {α : Type} {x : α} {A B pre post : List α} (h : pre ++ x :: post = A ++ B) :
    (∃ postA, A = pre ++ x :: postA ∧ post = postA ++ B) ∨ ∃ preB, pre = A ++ preB ∧ B = preB ++ x :: post := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hA, hb⟩ | ⟨c', hpre, hd⟩
  · cases a' with
    | nil =>
      right
      refine ⟨[], ?_, ?_⟩
      · rw [hA, List.append_nil, List.append_nil]
      · rw [List.nil_append] at hb ⊢; exact hb.symm
    | cons y a'' =>
      left
      rw [List.cons_append, List.cons.injEq] at hb
      refine ⟨a'', ?_, hb.2⟩
      rw [hA, hb.1]
  · right
    exact ⟨c', hpre, hd⟩

/-- Every event of a frame run's events lies on a path extending the run's own path. -/
theorem eventsFrom_paths {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat) (ev : Frame.Run.Event),
      ev ∈ Frame.Run.eventsFrom t path kept fs enc counter → path <+: eventPath ev := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat)
      (ev : Frame.Run.Event), ev ∈ Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter →
      path <+: eventPath ev from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he path kept fs enc counter ev hev
    cases he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_singleton.mp hev with rfl
    exact List.prefix_refl _
  | next hs rest ih =>
    intro out he path kept fs enc counter ev hev
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact List.prefix_refl _
    · exact ih out rfl _ _ _ _ _ ev hev
  | callDone hs he' hr rest ih =>
    intro out he path kept fs enc counter ev hev
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact List.prefix_refl _
    · exact ih out rfl _ _ _ _ _ ev hev
  | callRan hs he' child hr rest ihc ih =>
    intro out he path kept fs enc counter ev hev
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact List.prefix_refl _
    · rcases List.mem_append.mp hev with hev | hev
      · exact (List.prefix_append path [counter]).trans (ihc _ rfl _ _ _ _ _ ev hev)
      · rcases List.mem_cons.mp hev with rfl | hev
        · exact List.prefix_refl _
        · exact ih out rfl _ _ _ _ _ ev hev
  | callDoneEnd hs he' hr =>
    intro out he path kept fs enc counter ev hev
    cases he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_singleton.mp hev with rfl
    exact List.prefix_refl _
  | callRanEnd hs he' child hr ihc =>
    intro out he path kept fs enc counter ev hev
    cases he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact List.prefix_refl _
    · rcases List.mem_append.mp hev with hev | hev
      · exact (List.prefix_append path [counter]).trans (ihc _ rfl _ _ _ _ _ ev hev)
      · rcases List.mem_singleton.mp hev with rfl
        exact List.prefix_refl _

/-- J5's conclusion for a frame-start visit `v` followed by `post`, relative to the events of a
run at `path`. -/
def Contiguous (path : List Nat) (v : Frame.Run.Visit) (post : List Frame.Run.Event) : Prop :=
  ∃ inside after, post = inside ++ after ∧
    Frame.Run.eventsFrom v.node.run v.path v.kept true v.enclosing 0 = .visit v :: inside ∧
    (∀ e ∈ inside, v.path <+: eventPath e) ∧
    ((after = [] ∧ v.path = path) ∨ ∃ c rest i, after = .exit c :: rest ∧ v.path = c.path ++ [i])

/-- J5, for the events of any run whose frame-start flag implies a zero counter. -/
theorem eventsFrom_contiguous {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) :
    ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat),
      (fs = true → counter = 0) → ∀ (pre post : List Frame.Run.Event) (v : Frame.Run.Visit),
      Frame.Run.eventsFrom t path kept fs enc counter = pre ++ .visit v :: post → v.frameStart = true →
        Contiguous path v post := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat),
      (fs = true → counter = 0) → ∀ (pre post : List Frame.Run.Event) (v : Frame.Run.Visit),
      Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter = pre ++ .visit v :: post →
        v.frameStart = true → Contiguous path v post from aux t out rfl
  -- The head visit, when it starts a frame, is the whole list.
  have head : ∀ {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
      (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat),
      (fs = true → counter = 0) → ∀ (post : List Frame.Run.Event) (v : Frame.Run.Visit),
      Frame.Run.eventsFrom t path kept fs enc counter = .visit v :: post → v.frameStart = true →
        Contiguous path v post := by
    intro r out t path kept fs enc counter hfs post v hl hv
    have hhead : v = ⟨⟨r, out, t⟩, path, kept, fs, enc⟩ := by
      cases t <;>
      · rw [Frame.Run.eventsFrom] at hl
        simp only [List.cons.injEq, Frame.Run.Event.visit.injEq] at hl
        exact hl.1.symm
    subst hhead
    have hfs' : fs = true := hv
    have hc := hfs hfs'
    subst hfs' hc
    refine ⟨post, [], (List.append_nil _).symm, hl, fun e he => ?_, .inl ⟨rfl, rfl⟩⟩
    exact eventsFrom_paths t path kept true enc 0 e (by rw [hl]; exact List.mem_cons_of_mem _ he)
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he path kept fs enc counter hfs pre post v hl hv
    cases he
    have hl' := hl
    rw [Frame.Run.eventsFrom] at hl'
    rcases split_cons hl'.symm with ⟨rfl, -, -⟩ | ⟨pre', -, h⟩
    · exact head _ path kept fs enc counter hfs post v hl hv
    · rcases pre' with _ | ⟨_, _⟩ <;> cases h
  | next hs rest ih =>
    intro out he path kept fs enc counter hfs pre post v hl hv
    subst he
    have hl' := hl
    rw [Frame.Run.eventsFrom] at hl'
    rcases split_cons hl'.symm with ⟨rfl, -, -⟩ | ⟨pre', -, h⟩
    · exact head _ path kept fs enc counter hfs post v hl hv
    · exact ih out rfl path kept false enc counter (fun h => nomatch h) pre' post v h.symm hv
  | callDone hs he' hr rest ih =>
    intro out he path kept fs enc counter hfs pre post v hl hv
    subst he
    have hl' := hl
    rw [Frame.Run.eventsFrom] at hl'
    rcases split_cons hl'.symm with ⟨rfl, -, -⟩ | ⟨pre', -, h⟩
    · exact head _ path kept fs enc counter hfs post v hl hv
    · exact ih out rfl path kept false enc (counter + 1) (fun h => nomatch h) pre' post v h.symm hv
  | callRan hs he' child hr rest ihc ih =>
    intro out he path kept fs enc counter hfs pre post v hl hv
    subst he
    have hl' := hl
    rw [Frame.Run.eventsFrom] at hl'
    rcases split_cons hl'.symm with ⟨rfl, -, -⟩ | ⟨pre', -, h⟩
    · exact head _ path kept fs enc counter hfs post v hl hv
    · rcases split_append h with ⟨postA, hA, hpost⟩ | ⟨preB, -, hB⟩
      · obtain ⟨inside, after, hia, hfr, hpaths, hafter⟩ :=
          ihc _ rfl _ _ _ _ _ (fun _ => rfl) pre' postA v hA hv
        refine ⟨inside, after ++ _, by rw [hpost, hia, List.append_assoc], hfr, hpaths, .inr ?_⟩
        rcases hafter with ⟨rfl, hvp⟩ | ⟨c, rest', i, rfl, hvp⟩
        · exact ⟨_, _, counter, rfl, hvp⟩
        · exact ⟨c, _, i, rfl, hvp⟩
      · rcases split_cons hB.symm with ⟨rfl, hx, -⟩ | ⟨pre'', -, h2⟩
        · cases hx
        · exact ih out rfl path kept false enc (counter + 1) (fun h => nomatch h) pre'' post v h2.symm hv
  | callDoneEnd hs he' hr =>
    intro out he path kept fs enc counter hfs pre post v hl hv
    cases he
    have hl' := hl
    rw [Frame.Run.eventsFrom] at hl'
    rcases split_cons hl'.symm with ⟨rfl, -, -⟩ | ⟨pre', -, h⟩
    · exact head _ path kept fs enc counter hfs post v hl hv
    · rcases pre' with _ | ⟨_, _⟩ <;> cases h
  | callRanEnd hs he' child hr ihc =>
    intro out he path kept fs enc counter hfs pre post v hl hv
    cases he
    have hl' := hl
    rw [Frame.Run.eventsFrom] at hl'
    rcases split_cons hl'.symm with ⟨rfl, -, -⟩ | ⟨pre', -, h⟩
    · exact head _ path kept fs enc counter hfs post v hl hv
    · rcases split_append h with ⟨postA, hA, hpost⟩ | ⟨preB, -, hB⟩
      · obtain ⟨inside, after, hia, hfr, hpaths, hafter⟩ :=
          ihc _ rfl _ _ _ _ _ (fun _ => rfl) pre' postA v hA hv
        refine ⟨inside, after ++ _, by rw [hpost, hia, List.append_assoc], hfr, hpaths, .inr ?_⟩
        rcases hafter with ⟨rfl, hvp⟩ | ⟨c, rest', i, rfl, hvp⟩
        · exact ⟨_, _, counter, rfl, hvp⟩
        · exact ⟨c, _, i, rfl, hvp⟩
      · rcases split_cons hB.symm with ⟨rfl, hx, -⟩ | ⟨pre'', -, h2⟩
        · cases hx
        · rcases pre'' with _ | ⟨_, _⟩ <;> cases h2

/-- **J5.** -/
theorem subtree_contiguous : SubtreeContiguousStatement := by
  intro r out t pre post v hl hv
  obtain ⟨inside, after, h1, h2, h3, h4⟩ :=
    eventsFrom_contiguous t [] true true [] 0 (fun _ => rfl) pre post v hl hv
  refine ⟨inside, after, h1, h2, h3, ?_⟩
  rcases h4 with ⟨rfl, -⟩ | h
  · exact .inl rfl
  · exact .inr h

/-! ## A top-level frame that enters no code -/

/-- A top-level frame with no code execution finishes at entry, with the result `runTop` gives
(the counterpart, for `none`, of Jaune's `Frame.topLevelExecution?_eq_some` and
`Frame.runTop_settled`). -/
theorem runTop_done_of_no_execution {f : Frame} {result : Frame.Result}
    (accepted : f.runTop = .ok result) (noCode : f.topLevelExecution? = none) :
    enterWith f f.checkpoint = .done (.ok result) := by
  unfold Frame.topLevelExecution? at noCode
  split at noCode
  · cases noCode
  · next settled done =>
    have same : settled = .ok result := by
      rw [Frame.runTop_eq, done] at accepted
      exact accepted
    rw [done, same]

end Blanc.Chain
