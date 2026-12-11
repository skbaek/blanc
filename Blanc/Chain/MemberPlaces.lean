import Blanc.Chain.DelegateSpine
import Blanc.Chain.CodeHistoryRootCut
import Blanc.Chain.CodeHistoryStateCut
import Blanc.Chain.CodeHistoryEffects
import Blanc.Chain.WordsHistoryMessage
import Blanc.Chain.TopLevelFacts
import Blanc.Chain.Ether

/-!
# A delegation-closed set keeps its code at every place

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC pre-Cancun history, part 2 (a)).
`DelegateClosed.history_member_codes` gives the members' codes at the start and end of every block.
This file gives them at **every place** of a history (`History.points`: every visit, kept or rolled
back, every return boundary, every settlement sub-step, every block operation and tip), together
with the visit fact: a visit at a place running in a member's storage context executes a member's
code. Both hold from a **seed read at a block's end** (`runs[i].post`, the state an account proof
against block `i`'s state root reads) or at the history's start, under the guard for the blocks
after the seed only; any fork without state gas (every mainnet record Byzantium..BPO2,
`History.mainnet_forksSatisfy`).

* `CodeAtPoints`, `opPoints_code`: one account's stored code at every point of a body operation,
  from its code where the operation starts and no `SELFDESTRUCT` running as it (part 1's
  `NoSelfdestructAs` premise). Within a root no premise is needed (pre-Cancun deletion happens at
  the transaction's end); the settlement's deletion scan needs the account off the deletion set.
* `opPoints_visit`: a visit at a point of an operation is a visit of the operation's root.
* `MemberPoint`, `history_member_places`: the set version at every place from the seed.
* The bridge: `tipPoint_quiet` (a tip is `Quiet` for every account, so a seed at a block's end is a
  quiet root in the sense of `Blanc.Chain.Rooted`) and `History.tip_place` (the tip after block `i`
  is a place of the history, whose world is `runs[i].post`).
-/

namespace Blanc.Chain

open Jaune Blanc.Lift

/-! ## 1. One account, one operation -/

section Single

variable {a : Address} {code : ByteArray}

/-- Every point of the list holds `code` at `a`. -/
def CodeAtPoints (a : Address) (code : ByteArray) (pts : List Point) : Prop :=
  ∀ pt ∈ pts, pt.world.state.getCode a = code

theorem codeAtPoints_append {xs ys : List Point} (hx : CodeAtPoints a code xs)
    (hy : CodeAtPoints a code ys) : CodeAtPoints a code (xs ++ ys) :=
  fun pt hm => (List.mem_append.mp hm).elim (hx pt) (hy pt)

theorem codeAtPoints_cons {pt : Point} {pts : List Point}
    (h : pt.world.state.getCode a = code) (hs : CodeAtPoints a code pts) :
    CodeAtPoints a code (pt :: pts) :=
  fun p hp => (List.mem_cons.mp hp).elim (fun e => e ▸ h) (hs p)

/-- **A root's points hold the code**, given the root's entry holds it: its visits and return
boundaries (rolled-back ones included), its raw outcome and its settled world. -/
theorem rootPoints_code (b : Nat) (root : TopLevel.Execution) (hsize : code.size ≠ 0)
    (hroot : RootCodeAt root a code) : CodeAtPoints a code (rootPoints b root) := by
  obtain ⟨raw, evs⟩ := frame_events_keep_code root.run hsize hroot.entry [] true true [] 0
  rw [rootPoints_eq]
  refine codeAtPoints_append ?_ ?_
  · intro pt hp
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
    obtain ⟨o, ev, he, rfl⟩ := eventPoints_getElem b _ _ [] i pt hi
    exact evs ev (List.mem_of_getElem? he) b _ o
  · have hraw : (rawPoint b root).world.state.getCode a = code := by
      unfold rawPoint
      dsimp only
      cases ho : root.outcome with
      | error => exact hroot.entry
      | ok e => cases e <;> exact raw _ ho
    have hset : (settledPoint b root).world.state.getCode a = code := by
      unfold settledPoint settledWorld
      dsimp only
      split
      · rename_i hs
        obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hs
        exact ((settle_world hsettle).2 a hroot.depositOther).code.trans (raw e he)
      · exact hroot.checkpoint
    exact codeAtPoints_cons hraw (codeAtPoints_cons hset (fun _ h => nomatch h))

/-- **A top-level run's points hold the code**, given its input's checkpoint holds it and its root
(if any) is entered holding it. -/
theorem topPoints_code (b : Nat) {input : TopLevel.Input} {run : TopLevel.Result}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (hc : input.checkpoint.world.state.getCode a = code) (h : TopLevel.run input = .ok run)
    (hroot : ∀ root, run.execution? = some root → RootCodeAt root a code) :
    CodeAtPoints a code (topPoints b run) := by
  cases run with
  | refused => exact fun _ h => nomatch h
  | frame f refund top =>
    obtain ⟨hp, htop⟩ := topRun_frame_sources h
    obtain ⟨hck, _, hdep, _⟩ := prepare_code_noStateGas hsize hnd hn hin hc hp
    unfold topPoints
    refine codeAtPoints_cons hck ?_
    cases hr : f.topLevelExecution? with
    | some root => exact rootPoints_code b root hsize (hroot root hr)
    | none =>
      refine codeAtPoints_cons ?_ (fun _ h => nomatch h)
      have hen := runTop_done_of_no_execution htop hr
      have hprot : f.checkpoint.world.state.Protected a := by
        right
        change (f.checkpoint.world.state.getCode a).size ≠ 0
        rw [hck]
        exact hsize
      cases top with
      | success out gas meter w sub trail =>
        exact ((enterWith_keeps_account a f f.checkpoint hprot hdep).2 out gas meter w sub trail
          hen).code.trans hck
      | halt => exact hck
      | revert => exact hck

/-- The fee credits, the deletion scan and the sweep of a transaction hold the code, given the
message's settlement holds it and does not schedule `a`. -/
theorem txSettlementPoints_code (b : Nat) {run : Transaction.Result} (hsize : code.size ≠ 0)
    (hc : (run.messageResult.settlement run.entry).state.getCode a = code)
    (hd : a ∉ (run.messageResult.settlement run.entry).accountsToDelete) :
    CodeAtPoints a code (txSettlementPoints b run) := by
  have href : (txRefundState run).getCode a = code := code_addBalance hsize hc _ _
  have htip : (txTipState run).getCode a = code := code_addBalance hsize href _ _
  have hnot : a ∉ txDeleting run := fun h => hd (Std.HashSet.mem_toList.mp h)
  have hdel : ∀ st ∈ txDeletionScan run, st.getCode a = code :=
    fun st hs => (selfDestructScan_keep_code hnot st hs).trans htip
  have hdeleted : (txDeletedState run).getCode a = code := code_last htip hdel
  have hsweep : ∀ st ∈ txSweepScan run, st.getCode a = code :=
    code_scan hdeleted (fun _ x h => sweepStep_keep_code hsize h x)
  unfold txSettlementPoints
  refine codeAtPoints_append (codeAtPoints_append ?_ ?_) ?_
  · exact codeAtPoints_cons href (codeAtPoints_cons htip (fun _ h => nomatch h))
  · intro pt hpt
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpt
    obtain ⟨st, hs, rfl⟩ := txDeletionPoints_get hi
    exact hdel st (List.mem_of_getElem? hs)
  · intro pt hpt
    obtain ⟨st, hs, rfl⟩ := List.mem_map.mp hpt
    exact hsweep st (List.mem_of_mem_tail hs)

/-- **A body operation's points hold the code**, given the code where the operation starts and
that no visit of its root running as `a` is at `SELFDESTRUCT`. -/
theorem opPoints_code (b : Nat) {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} (hsize : code.size ≠ 0)
    (hnd : ¬ isValidDelegation code) (hn : block.rules.stateGas = none)
    (hc : q.state.getCode a = code) (h : Body.stepRecorded block q op = .ok (rec, next))
    (safe : ∀ root, rec.execution? = some root → ∀ v ∈ root.run.visits,
      v.node.start.context.recipient = a → v.node.start.getOp ≠ some (.halt .selfdestruct)) :
    CodeAtPoints a code (opPoints b q.state rec) := by
  have hroot := fun root (hr : rec.execution? = some root) =>
    stepRun_root_code hsize hnd hn hc h hr
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨_, prepared, hp, hentry, htop⟩ := transaction_run_input hrun
    obtain ⟨horig, hb, hin, hinit⟩ := transaction_prepare_start hp
    have hck := (transaction_prepare_code hsize hc hp).2.2
    rw [← hentry] at horig hb hin hinit hck
    have hn' : run.entry.message.context.block.rules.stateGas = none := by rw [hb]; exact hn
    obtain ⟨hset, hdel⟩ := topLevel_settlement_code_noDeletion hsize hnd hn' hin hck (hinit a) htop
      (fun root hr => safe root hr)
    change CodeAtPoints a code (txPoints b run)
    rw [txPoints_eq_settlement]
    refine codeAtPoints_cons (by rw [horig]; exact hc) (codeAtPoints_cons hck ?_)
    exact codeAtPoints_append (topPoints_code b hsize hnd hn' hin hck htop hroot)
      (txSettlementPoints_code b hsize hset hdel)
  | systemCall addr d i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨data, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hstate, hb, hin, _, htop⟩ := systemRun_input (Except.mapError_eq_ok_iff.mp hr)
    have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hb]; exact hn
    have hck : sr.input.checkpoint.world.state.getCode a = code := by rw [hstate]; exact hc
    exact codeAtPoints_cons hck (topPoints_code b hsize hnd hn' hin hck htop hroot)
  | requestCall kind addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hr, h⟩ := Except.bind_eq_ok h
    cases h
    obtain ⟨hstate, hb, hin, _, htop⟩ := systemRun_input (requestCall_native hr)
    have hn' : sr.input.message.context.block.rules.stateGas = none := by rw [hb]; exact hn
    have hck : sr.input.checkpoint.world.state.getCode a = code := by rw [hstate]; exact hc
    exact codeAtPoints_cons hck (topPoints_code b hsize hnd hn' hin hck htop hroot)
  | withdrawals ws i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    have hs := code_scan (xs := ws) (f := withdrawalStep) hc (fun _ wd h => code_addBalance hsize h _ _)
    intro pt hpt
    obtain ⟨st, hm, rfl⟩ := List.mem_map.mp hpt
    exact hs st (List.mem_of_mem_tail hm)
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    refine codeAtPoints_cons ?_ (fun _ h => nomatch h)
    have hcredit := code_addBalance hsize hc cb reward.toU256
    change (creditAll credits (q.state.addBalance cb reward.toU256)).getCode a = code
    unfold creditAll
    rw [← scanl_getLast]
    exact code_last hcredit (code_scan hcredit (fun _ credit h => code_addBalance hsize h credit.1 _))
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact fun _ h => nomatch h
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact fun _ h => nomatch h
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact fun _ h => nomatch h

end Single

/-! ## 2. Visits at an operation's points -/

private theorem rootPoints_visit (b : Nat) (root : TopLevel.Execution) {pt : Point}
    (hp : pt ∈ rootPoints b root) {v : Frame.Run.Visit} (hv : pt.visit = some v) :
    v ∈ root.run.visits := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  unfold rootPoints at hj
  by_cases hin : j < (eventPoints b (Frame.settlementCommits root.frame root.outcome) []
      (Frame.Run.events root.run)).length
  · rw [List.getElem?_append_left hin] at hj
    obtain ⟨outer, ev, hev, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hj
    obtain ⟨rfl, _⟩ := eventPoint_visit _ _ outer ev v hv
    exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hev, rfl⟩
  · rw [List.getElem?_append_right (by omega)] at hj
    have hm := List.mem_of_getElem? hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> cases hv

private theorem topPoints_visit (b : Nat) (run : TopLevel.Result) {pt : Point}
    (hp : pt ∈ topPoints b run) {v : Frame.Run.Visit} (hv : pt.visit = some v) :
    ∃ root, run.execution? = some root ∧ v ∈ root.run.visits := by
  cases run with
  | refused => cases hp
  | frame f refund result =>
    unfold topPoints at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hv
    cases ht : f.topLevelExecution? with
    | none =>
      rw [ht] at hp
      rcases List.mem_singleton.mp hp with rfl
      cases hv
    | some root =>
      rw [ht] at hp
      exact ⟨root, ht, rootPoints_visit b root hp hv⟩

/-- **A visit at a point of an operation is a visit of the operation's root.** -/
theorem opPoints_visit (b : Nat) (σ : State) (rec : Body.OperationResult) {pt : Point}
    (hp : pt ∈ opPoints b σ rec) {v : Frame.Run.Visit} (hv : pt.visit = some v) :
    ∃ root, rec.execution? = some root ∧ v ∈ root.run.visits := by
  cases rec with
  | systemCall _ _ sr | requestCall _ _ _ sr =>
    unfold opPoints sysPoints at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hv
    · exact topPoints_visit b _ hp hv
  | transaction run =>
    change pt ∈ txPoints b run at hp
    rw [txPoints_eq_settlement] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hv
    rcases List.mem_cons.mp hp with rfl | hp
    · cases hv
    rcases List.mem_append.mp hp with hp | hp
    · exact topPoints_visit b _ hp hv
    · unfold txSettlementPoints at hp
      rcases List.mem_append.mp hp with hp | hp
      rcases List.mem_append.mp hp with hp | hp
      · rcases List.mem_cons.mp hp with rfl | hp
        · cases hv
        rcases List.mem_singleton.mp hp with rfl
        cases hv
      · obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
        obtain ⟨st, _, rfl⟩ := txDeletionPoints_get hi
        cases hv
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
        cases hv
  | withdrawals _ ws =>
    unfold opPoints at hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    cases hv
  | rewards =>
    unfold opPoints at hp
    rcases List.mem_singleton.mp hp with rfl
    cases hv
  | depositRequests => cases hp
  | buildAccessList => cases hp
  | checkAccessListLimit => cases hp

/-- The state a body operation leaves is `opAfter` of its record. -/
theorem stepRecorded_opAfter {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult}
    (h : Body.stepRecorded block q op = .ok (rec, next)) : next.state = opAfter q.state rec := by
  cases op with
  | transaction tx i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, _, h⟩ := Except.bind_eq_ok h
    cases h
    rfl
  | systemCall addr d i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨data, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨run, _, h⟩ := Except.bind_eq_ok h
    cases h
    rfl
  | requestCall kind addr i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨run, _, h⟩ := Except.bind_eq_ok h
    cases h
    rfl
  | withdrawals ws i =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    rfl
  | rewards cb r credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    rfl
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    rfl
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    rfl
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    rfl

/-! ## 3. The set, through a body and a block -/

variable {A : List Address} {codeOf : Address → ByteArray}

/-- **What holds of a delegation-closed set at a point**: every member holds its code, and a visit
at the point running in a member's storage context executes a member's code. -/
def MemberPoint (A : List Address) (codeOf : Address → ByteArray) (pt : Point) : Prop :=
  CodesHeld A codeOf pt.world.state ∧
    ∀ v, pt.visit = some v → v.node.start.context.recipient ∈ A →
      RunsMemberCode A codeOf v.node.start.context

/-- A body operation's points satisfy `MemberPoint`, given the members' codes where it starts. -/
theorem opPoints_member (hm : MemberCodes A codeOf) (b : Nat) {block : BlockContext}
    {q next : Jaune.Body.InterimResult} {op : BodyOperation} {rec : Body.OperationResult}
    (hn : block.rules.stateGas = none) (hc : CodesHeld A codeOf q.state)
    (h : Body.stepRecorded block q op = .ok (rec, next))
    (hg : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits) :
    ∀ pt ∈ opPoints b q.state rec, MemberPoint A codeOf pt := by
  have hroot : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root :=
    fun root hr c hcA => stepRun_root_code (hm.size_ne c hcA) (hm.not_designator c hcA) hn
      (hc c hcA) h hr
  intro pt hpt
  refine ⟨fun c hcA => opPoints_code b (hm.size_ne c hcA) (hm.not_designator c hcA) hn (hc c hcA) h
    (fun root hr => root_noSelfdestruct hm (hroot root hr) (hg root hr (hroot root hr)) hcA) pt hpt, ?_⟩
  intro v hv hvr
  obtain ⟨root, hr, hvis⟩ := opPoints_visit b q.state rec hpt hv
  obtain ⟨ev, hev, hvisit⟩ := List.mem_filterMap.mp hvis
  cases ev with
  | exit => cases hvisit
  | visit w =>
    simp only [Frame.Run.Event.visit?, Option.some.injEq] at hvisit
    subst w
    have hra := hroot root hr
    exact frame_visit_member_code hm root.run (hra _ hvr).noStateGas
      (fun c hcA => (hra c hcA).entry)
      (fun hr' => ⟨_, hr', (hra _ hr').executes rfl⟩) [] true true [] 0 (hg root hr hra) hev hvr

theorem body_member_points (hm : MemberCodes A codeOf) (b : Nat) {block : BlockContext}
    {q : Jaune.Body.InterimResult} {ops : List BodyOperation} {res : Body.RecordedResult}
    (hn : block.rules.stateGas = none) (hc : CodesHeld A codeOf q.state)
    (h : Body.runRecorded block q ops = .ok res)
    (hg : ∀ root ∈ res.records.filterMap Body.OperationResult.execution?,
      CodesAtRoot A codeOf root → MemberGuarded A codeOf root.run.visits) :
    ∀ pt ∈ opsPoints b q.state res.records, MemberPoint A codeOf pt := by
  induction ops generalizing q res with
  | nil =>
    cases h
    exact fun _ h => nomatch h
  | cons op ops ih =>
    unfold Body.runRecorded at h
    obtain ⟨⟨rec, next⟩, hstep, h⟩ := Except.bind_eq_ok h
    obtain ⟨⟨tail, endPrefix⟩, hbody, h⟩ := Except.bind_eq_ok h
    cases h
    have hg1 : ∀ root, rec.execution? = some root → CodesAtRoot A codeOf root →
        MemberGuarded A codeOf root.run.visits :=
      fun root hr => hg root (List.mem_filterMap.mpr ⟨rec, List.mem_cons_self, hr⟩)
    have hhead := opPoints_member hm b hn hc hstep hg1
    have hnext := (stepRun_member_codes hm hn hc hstep hg1).1
    have hst := stepRecorded_opAfter hstep
    rw [opsPoints]
    intro pt hpt
    rcases List.mem_append.mp hpt with hpt | hpt
    · exact hhead pt hpt
    · rw [← hst] at hpt
      exact ih (res := ⟨tail, endPrefix⟩) hnext hbody (fun root hr =>
        hg root (List.mem_filterMap.mpr (by
          obtain ⟨x, hx, hxr⟩ := List.mem_filterMap.mp hr
          exact ⟨x, List.mem_cons_of_mem _ hx, hxr⟩))) pt hpt

theorem blockRun_member_points (hm : MemberCodes A codeOf) {cfg : ChainConfig} (r : Block.Run cfg)
    (b : Nat) (hf : HistoryFork r.fork) (hc : CodesHeld A codeOf r.parent.state)
    (hg : ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits) :
    ∀ pt ∈ opsPoints b r.parent.state r.body.operationResults, MemberPoint A codeOf pt := by
  have hb := r.run_eq
  unfold Block.runBodyRecorded at hb
  obtain ⟨_, _, hb⟩ := Except.bind_eq_ok hb
  obtain ⟨⟨records, final⟩, hbody, hb⟩ := Except.bind_eq_ok hb
  have hr := (Except.ok.inj hb).symm
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf
  have hg' : ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root →
      MemberGuarded A codeOf root.run.visits := hg
  rw [hr] at hg'
  rw [hr]
  exact body_member_points (res := ⟨records, final⟩) hm b hn hc hbody hg'

theorem memberPoint_tip (b : Nat) {s : State} (h : CodesHeld A codeOf s) :
    MemberPoint A codeOf (tipPoint b s) :=
  ⟨h, fun _ hv => nomatch hv⟩

/-! ## 4. A history, from a seed -/

private def blockPts {cfg : ChainConfig} (x : Block.Run cfg × Nat) : List Point :=
  opsPoints x.2 x.1.parent.state x.1.body.operationResults ++ [tipPoint (x.2 + 1) x.1.post.state]

private theorem isHistory_member_points (hm : MemberCodes A codeOf) {cfg : ChainConfig}
    {start now : BlockChain} {runs : List (Block.Run cfg)} (h : IsHistory cfg start runs now)
    (covered : ∀ r ∈ runs, HistoryFork r.fork) (k : Nat)
    (hg : ∀ i r, runs[i]? = some r → k ≤ i →
      ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root → MemberGuarded A codeOf root.run.visits)
    (h0 : k = 0 → CodesHeld A codeOf start.state)
    (hs : ∀ i r, runs[i]? = some r → i + 1 = k → CodesHeld A codeOf r.post.state) :
    (∀ pt ∈ runs.zipIdx.flatMap blockPts, k ≤ pt.block → MemberPoint A codeOf pt) ∧
      (k ≤ runs.length → CodesHeld A codeOf now.state) := by
  induction h with
  | refl =>
    refine ⟨fun _ h => (nomatch h), fun hk => h0 ?_⟩
    rw [List.length_nil] at hk
    omega
  | @step runs last hpre ih =>
    have lift : ∀ i r, runs[i]? = some r → (runs ++ [last])[i]? = some r := fun i r hi => by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).1]
      exact hi
    have hlastIdx : (runs ++ [last])[runs.length]? = some last := by
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have hlast := List.mem_append_right runs (List.mem_singleton_self last)
    obtain ⟨hpts, hnow⟩ := ih (fun r hr => covered r (List.mem_append_left _ hr))
      (fun i r hi hk => hg i r (lift i r hi) hk) (fun i r hi hk => hs i r (lift i r hi) hk)
    have hpost : k ≤ runs.length + 1 → CodesHeld A codeOf last.post.state := fun hk => by
      rcases Nat.lt_or_ge runs.length k with hlt | hle
      · exact hs runs.length last hlastIdx (by omega)
      · exact (blockRun_member_codes hm last (covered last hlast) (hnow hle)
          (hg runs.length last hlastIdx hle)).1
    refine ⟨?_, fun hk => hpost (by rw [List.length_append, List.length_singleton] at hk; exact hk)⟩
    rw [List.zipIdx_append, List.flatMap_append]
    simp only [Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]
    intro pt hpt hk
    rcases List.mem_append.mp hpt with hpt | hpt
    · exact hpts pt hpt hk
    · unfold blockPts at hpt
      dsimp only at hpt
      rcases List.mem_append.mp hpt with hpt | hpt
      · have hb := opsPoints_block _ _ pt hpt
        have hle : k ≤ runs.length := hb ▸ hk
        exact blockRun_member_points hm last runs.length (covered last hlast) (hnow hle)
          (hg runs.length last hlastIdx hle) pt hpt
      · rcases List.mem_singleton.mp hpt with rfl
        exact memberPoint_tip _ (hpost hk)

/-- **A delegation-closed set keeps its code at every place, from a seed.** Under the forks without
state gas (every mainnet record Byzantium..BPO2, `History.mainnet_forksSatisfy`): let the members
hold their nonempty non-designator codes at the seed, which is the history's start (`k = 0`) or
the end of block `k - 1` (`runs[k-1].post`, `hs`), and let every root of the blocks from `k` on be
guarded (`MemberGuarded`). Then at every place of block `k` or later (every point of those blocks'
executions, rolled-back ones included, and every tip after them) every member holds exactly its
code, and a visit running in a member's storage context executes a member's code. -/
theorem history_member_places (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) (k : Nat)
    (hg : ∀ i r, hist.runs[i]? = some r → k ≤ i →
      ∀ root ∈ r.body.executions, CodesAtRoot A codeOf root → MemberGuarded A codeOf root.run.visits)
    (h0 : k = 0 → CodesHeld A codeOf hist.start.state)
    (hs : ∀ i r, hist.runs[i]? = some r → i + 1 = k → CodesHeld A codeOf r.post.state)
    (j : hist.Place) (hj : k ≤ (hist.pt j).block) : MemberPoint A codeOf (hist.pt j) := by
  have hp : hist.pt j ∈ hist.points := List.get_mem _ _
  have hk := hj
  unfold History.points at hp
  rcases List.mem_cons.mp hp with htip | hp
  · rw [htip] at hk ⊢
    exact memberPoint_tip 0 (h0 (Nat.le_zero.mp hk))
  · exact (isHistory_member_points hm hist.isHistory hcov k hg h0 hs).1 _ hp hk

/-- **From a seed read at the end of block `i`.** The members' codes, read in `runs[i].post` (an
account proof against block `i`'s state root), and the guard on the later blocks give the members'
codes and the visit fact at every place of every later block. -/
theorem history_member_places_after (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) {i : Nat} {r : Block.Run hist.cfg} (hr : hist.runs[i]? = some r)
    (hseed : CodesHeld A codeOf r.post.state)
    (hg : ∀ i' r', hist.runs[i']? = some r' → i < i' →
      ∀ root ∈ r'.body.executions, CodesAtRoot A codeOf root → MemberGuarded A codeOf root.run.visits)
    (j : hist.Place) (hj : i + 1 ≤ (hist.pt j).block) : MemberPoint A codeOf (hist.pt j) :=
  history_member_places hist hcov hm (i + 1) (fun i' r' h hle => hg i' r' h hle)
    (fun h => nomatch h) (fun i' r' h he => by
      cases Nat.succ.inj he
      rw [hr, Option.some.injEq] at h
      exact h ▸ hseed) j hj

/-! ## 5. The bridge to a quiet root -/

/-- **A tip is quiet for every account**: kept, inside no frame, nothing scheduled for deletion. So
a seed at a block's end is a quiet root in the sense of `Blanc.Chain.Rooted`. -/
theorem tipPoint_quiet (a : Address) (b : Nat) (s : State) : Quiet a (tipPoint b s) :=
  ⟨rfl, fun _ h => (nomatch h), fun h => (nomatch h)⟩

/-- **The tip after block `i` is a place of the history**, whose world is `runs[i].post`. -/
theorem History.tip_place (hist : History) {i : Nat} {r : Block.Run hist.cfg}
    (hr : hist.runs[i]? = some r) :
    ∃ p : hist.Place, hist.pt p = tipPoint (i + 1) r.post.state := by
  have hmem : tipPoint (i + 1) r.post.state ∈ hist.points := by
    unfold History.points
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨(r, i), ?_, ?_⟩)
    · exact List.mem_zipIdx_iff_getElem?.mpr hr
    · exact List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨p, hp⟩ := List.mem_iff_get.mp hmem
  exact ⟨p, hp⟩

/-- **From the tip after a block, by place.** With the seed read at the end of block `i` and the
guard on the later blocks, every place at or after that block's tip has `MemberPoint`. -/
theorem history_member_places_from_tip (hist : History) (hcov : hist.ForksSatisfy HistoryFork)
    (hm : MemberCodes A codeOf) {i : Nat} {r : Block.Run hist.cfg} (hr : hist.runs[i]? = some r)
    (hseed : CodesHeld A codeOf r.post.state)
    (hg : ∀ i' r', hist.runs[i']? = some r' → i < i' →
      ∀ root ∈ r'.body.executions, CodesAtRoot A codeOf root → MemberGuarded A codeOf root.run.visits)
    {p : hist.Place} (hp : hist.pt p = tipPoint (i + 1) r.post.state)
    (j : hist.Place) (hj : p ≤ j) : MemberPoint A codeOf (hist.pt j) := by
  have hb := History.block_mono hist hj
  rw [hp] at hb
  exact history_member_places_after hist hcov hm hr hseed hg j hb

end Blanc.Chain
