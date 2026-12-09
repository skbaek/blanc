import Blanc.Chain.FrameFacts
import Blanc.Chain.SpineBridgeFacts
import Jaune.FrameRun.Sized

/-!
# Frame provenance and size bounds at history places

A visit in `History.points` comes from an actual root of an accepted block.
The root and every visit of its run share the block's rules. Frame-start visits
therefore inherit Jaune's calldata and child-output bounds when the fork has no state gas.
-/

namespace Blanc.Chain

open Jaune

private def VisitsFrom (roots : List TopLevel.Execution) (points : List Point) : Prop :=
  ∀ pt ∈ points, ∀ v, pt.visit = some v →
    ∃ root ∈ roots, v ∈ root.run.visits

private theorem visitsFrom_empty {roots : List TopLevel.Execution} {points : List Point}
    (h : ∀ pt ∈ points, pt.visit = none) : VisitsFrom roots points := by
  intro pt hpt v hv
  rw [h pt hpt] at hv
  cases hv

private theorem visitsFrom_append {roots : List TopLevel.Execution} {xs ys : List Point}
    (hx : VisitsFrom roots xs) (hy : VisitsFrom roots ys) : VisitsFrom roots (xs ++ ys) :=
  fun pt hpt => (List.mem_append.mp hpt).elim (hx pt) (hy pt)

private theorem visitsFrom_cons {roots : List TopLevel.Execution} {pt : Point} {points : List Point}
    (hn : pt.visit = none) (h : VisitsFrom roots points) : VisitsFrom roots (pt :: points) := by
  rw [← List.singleton_append]
  exact visitsFrom_append (visitsFrom_empty fun _ hm => List.mem_singleton.mp hm ▸ hn) h

private theorem visitsFrom_rootPoints (b : Nat) {roots : List TopLevel.Execution} {root : TopLevel.Execution}
    (hr : root ∈ roots) : VisitsFrom roots (rootPoints b root) := by
  intro pt hp v hv
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  unfold rootPoints at hj
  by_cases hin : j < (eventPoints b (Frame.settlementCommits root.frame root.outcome) []
      (Frame.Run.events root.run)).length
  · rw [List.getElem?_append_left hin] at hj
    obtain ⟨outer, ev, hev, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hj
    obtain ⟨rfl, _⟩ := eventPoint_visit _ _ outer ev v hv
    exact ⟨root, hr, List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hev, rfl⟩⟩
  · rw [List.getElem?_append_right (by omega)] at hj
    have hm := List.mem_of_getElem? hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> cases hv

private theorem visitsFrom_topPoints (b : Nat) {roots : List TopLevel.Execution} {run : TopLevel.Result}
    (hr : ∀ root, run.execution? = some root → root ∈ roots) :
    VisitsFrom roots (topPoints b run) := by
  cases run with
  | refused => exact visitsFrom_empty fun _ h => nomatch h
  | frame f refund result =>
    unfold topPoints
    refine visitsFrom_cons rfl ?_
    cases ht : f.topLevelExecution? with
    | none => exact visitsFrom_empty fun _ hm => List.mem_singleton.mp hm ▸ rfl
    | some root => exact visitsFrom_rootPoints b (hr _ ht)

private theorem visitsFrom_txPoints (b : Nat) {roots : List TopLevel.Execution} {run : Transaction.Result}
    (hr : ∀ root, run.messageResult.execution? = some root → root ∈ roots) :
    VisitsFrom roots (txPoints b run) := by
  unfold txPoints
  dsimp only
  refine visitsFrom_cons rfl (visitsFrom_cons rfl ?_)
  refine visitsFrom_append (visitsFrom_append (visitsFrom_append
    (visitsFrom_topPoints b hr) ?_) ?_) ?_
  · exact visitsFrom_empty fun pt hpt => by
      rcases List.mem_cons.mp hpt with rfl | hm
      · rfl
      rcases List.mem_singleton.mp hm with rfl
      rfl
  all_goals
    exact visitsFrom_empty fun pt hpt => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt
      rfl

private theorem visitsFrom_opsPoints (b : Nat) (roots : List TopLevel.Execution)
    (ops : List Body.OperationResult) (state : State)
    (hr : ∀ op ∈ ops, ∀ root, op.execution? = some root → root ∈ roots) :
    VisitsFrom roots (opsPoints b state ops) := by
  induction ops generalizing state with
  | nil => exact visitsFrom_empty fun _ h => nomatch h
  | cons op ops ih =>
    rw [opsPoints]
    refine visitsFrom_append ?_ (ih _ fun o ho => hr o (List.mem_cons_of_mem _ ho))
    have hroot := hr op (List.mem_cons_self ..)
    cases op with
    | systemCall _ _ sr | requestCall _ _ _ sr =>
      exact visitsFrom_cons rfl (visitsFrom_topPoints b hroot)
    | transaction run => exact visitsFrom_txPoints b hroot
    | withdrawals _ ws =>
      exact visitsFrom_empty fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
    | rewards => exact visitsFrom_empty fun _ hm => List.mem_singleton.mp hm ▸ rfl
    | depositRequests | buildAccessList | checkAccessListLimit =>
      exact visitsFrom_empty fun _ h => nomatch h

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- A visit at a history place belongs to a root of an accepted block in that history. -/
theorem History.visit_mem_roots (hist : History) {j : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some v) :
    ∃ r ∈ hist.runs, ∃ root ∈ r.body.executions, v ∈ root.run.visits := by
  have hp : hist.pt j ∈ hist.points := List.get_mem _ _
  unfold History.points at hp
  rcases List.mem_cons.mp hp with htip | hp
  · rw [htip] at hv
    cases hv
  obtain ⟨⟨r, b⟩, hkb, hp⟩ := List.mem_flatMap.mp hp
  have hop := visitsFrom_opsPoints b r.body.executions r.body.operationResults r.parent.state
    (fun op hm root hr => List.mem_filterMap.mpr ⟨op, hm, hr⟩)
  have ht : VisitsFrom r.body.executions [tipPoint (b + 1) r.post.state] :=
    visitsFrom_empty fun _ hm => List.mem_singleton.mp hm ▸ rfl
  have hrun : r ∈ hist.runs := by
    have hm : r ∈ (hist.runs.zipIdx).map Prod.fst :=
      List.mem_map.mpr ⟨(r, b), hkb, rfl⟩
    rw [List.zipIdx_map_fst] at hm
    exact hm
  exact ⟨r, hrun, visitsFrom_append hop ht _ hp _ hv⟩

end Jaune

namespace Blanc.Chain

open Jaune

private theorem prepare_block {input : TopLevel.Input} {message : Message} {checkpoint : Frame.State}
    {refund : Nat} (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.prepare input = .ok (.frame message checkpoint refund)) :
    message.context.block = input.message.context.block := by
  simp only [TopLevel.prepare, hn] at h
  change TopLevel.prepareWithoutStateGas input = _ at h
  unfold TopLevel.prepareWithoutStateGas at h
  split at h
  · split at h
    · cases h
    · cases h
      rfl
  · obtain ⟨⟨i, r⟩, hi, h⟩ := Except.bind_eq_ok h
    cases h
    have hb : i.message.context.block = input.message.context.block := by
      unfold TopLevel.applyAuthorizations at hi
      split at hi
      · cases hi
        rfl
      · obtain ⟨⟨mid, rmid⟩, hloop, hi⟩ := Except.bind_eq_ok hi
        dsimp only at hi
        split at hi
        · cases hi
        · cases hi
          show mid.message.context.block = _
          rw [authorizationLoop_message hloop]
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split <;> exact hb

private theorem topLevel_root_block {input : TopLevel.Input} {run : TopLevel.Result} {root : TopLevel.Execution}
    (hn : input.message.context.block.rules.stateGas = none)
    (accepted : TopLevel.run input = .ok run) (entry : run.execution? = some root) :
    root.running.context.block = input.message.context.block := by
  unfold TopLevel.run at accepted
  obtain ⟨prepared, hp, accepted⟩ := Except.bind_eq_ok accepted
  cases prepared with
  | refused => cases accepted; cases entry
  | frame message checkpoint refund =>
    have hb := prepare_block hn hp
    simp only [TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at accepted
    cases htop : Frame.runTop ⟨message, checkpoint⟩ with
    | error e => rw [htop] at accepted; cases accepted
    | ok top =>
      rw [htop] at accepted
      cases accepted
      have entered : Frame.topLevelExecution? ⟨message, checkpoint⟩ = some root := entry
      obtain ⟨running, he, rfl⟩ := Frame.topLevelExecution?_eq_some entered
      show running.context.block = _
      obtain ⟨_, hctx, _⟩ := Frame.enterWith_run he
      rw [hctx]
      exact hb

private theorem root_noStateGas {cfg : ChainConfig} {r : Block.Run cfg} {root : TopLevel.Execution}
    (hr : root ∈ r.body.executions) (hf : r.fork.ruleSet.stateGas = none) :
    root.running.context.block.rules.stateGas = none := by
  have hex := r.run_eq
  unfold Block.runBodyRecorded at hex
  obtain ⟨decoded, _, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨⟨ops, final⟩, hbody, hex⟩ := Except.bind_eq_ok hex
  unfold Block.BodyRecord.executions at hr
  rw [← Except.ok.inj hex] at hr
  obtain ⟨rec, hrec, hentry⟩ := List.mem_filterMap.mp hr
  obtain ⟨q, op, next, hstep⟩ := body_run_records hbody _ hrec
  obtain ⟨input, run, hrun, hroot, hb⟩ := stepRun_root_with_block hstep hentry
  have hnone : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf
  exact (congrArg (fun b : BlockContext => b.rules.stateGas)
    ((topLevel_root_block (hb ▸ hnone) hrun hroot).trans hb)).trans hnone

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- Every actual visit inherits the no-state-gas property of its root's block. -/
theorem History.visit_noStateGas (hist : History) (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none)) {j : hist.Place}
    {v : Frame.Run.Visit} (hv : (hist.pt j).visit = some v) :
    v.node.start.context.block.rules.stateGas = none := by
  obtain ⟨r, hr, root, hroot, hvisit⟩ := hist.visit_mem_roots hv
  rw [Frame.Run.visits_block root.run hvisit]
  exact root_noStateGas hroot (hcov r hr)

/-- A frame-start place names a frame of an accepted root and runs without state gas. -/
theorem History.frame_start_mem_roots (hist : History) (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none)) {j : hist.Place}
    {v : Frame.Run.Visit} (hv : (hist.pt j).visit = some v) (hstart : v.frameStart = true) :
    ∃ r ∈ hist.runs, ∃ root ∈ r.body.executions, v.node ∈ root.run.frames ∧
      v.node.start.context.block.rules.stateGas = none := by
  obtain ⟨r, hr, root, hroot, hvisit⟩ := hist.visit_mem_roots hv
  exact ⟨r, hr, root, hroot, List.mem_map.mpr ⟨v, List.mem_filter.mpr ⟨hvisit, hstart⟩, rfl⟩,
    hist.visit_noStateGas hcov hv⟩

end Jaune

namespace Blanc.Chain

open Jaune

private theorem nodeSpawn_childResult (x : Frame.Run.Node) :
    (nodeSpawn x).map Spawn.result = x.head.childResult? := by
  unfold nodeSpawn spawnOf bare
  cases x.head <;> rfl

private theorem replyBytes_result {result : Except Fault Frame.Result} {out : Bytes}
    (h : replyBytes? result = some out) : ∃ res, result = .ok res ∧ res.output = out := by
  cases result with
  | error => cases h
  | ok res =>
    cases res with
    | revert => cases h
    | halt => cases h
    | success =>
      cases h
      exact ⟨_, rfl, rfl⟩

/-- Each successful reply on the spine fits in the legacy memory bound of the entered frame. -/
theorem frame_spine_reply_length_lt {F : Frame.Run.Node}
    (noGas : F.start.context.block.rules.stateGas = none)
    (potential : Machine.memoryPotential F.start.state.machine < 2 ^ 63) :
    ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
      ∀ out, replyBytes? s.result = some out → out.length < 2 ^ 63 := by
  intro x hx s spawned out reply
  obtain ⟨res, result, rfl⟩ := replyBytes_result reply
  apply Frame.Run.spine_childResult_output_length_lt_two_pow_63 F.run noGas potential hx
  rw [← nodeSpawn_childResult, spawned, Option.map_some, result]

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- Frames of a recorded root inherit its fork rules and have entered machine states, bounded
calldata and bounded replies on their spines. -/
theorem History.root_frame_inputs (hist : History)
    (forks : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none))
    {block : Block.Run hist.cfg} (recorded : block ∈ hist.runs)
    {root : TopLevel.Execution} (inBlock : root ∈ block.body.executions) {F : Frame.Run.Node}
    (inRoot : F ∈ root.run.frames) :
    F.start.Entered ∧ F.start.context.block.rules.stateGas = none ∧
      F.start.context.calldata.length < 2 ^ 63 ∧
      ∀ x ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn x = some s →
        ∀ out, replyBytes? s.result = some out → out.length < 2 ^ 63 := by
  have inHistory : root ∈ hist.executions := List.mem_flatMap.mpr ⟨block, recorded, inBlock⟩
  have rootNoGas := root_noStateGas inBlock (forks block recorded)
  have fromVisit := inRoot
  simp only [Frame.Run.frames, List.mem_map, List.mem_filter] at fromVisit
  obtain ⟨v, ⟨visited, atStart⟩, rfl⟩ := fromVisit
  have noGas : v.node.start.context.block.rules.stateGas = none := by
    rw [Frame.Run.visits_block root.run visited]
    exact rootNoGas
  have entered := Frame.Run.visits_entered root.run (hist.executions_run_entered root inHistory).2 visited atStart
  refine ⟨entered, noGas, hist.frames_calldata_length_lt_two_pow_63 inHistory inRoot noGas, ?_⟩
  intro x hx s spawned out reply
  obtain ⟨res, result, rfl⟩ := replyBytes_result reply
  apply hist.frames_spine_childResult_output_length_lt_two_pow_63 inHistory inRoot noGas hx
  rw [← nodeSpawn_childResult, spawned, Option.map_some, result]

/-- At a frame-start place, calldata and every successful reply on the frame's spine are shorter
than `2 ^ 63` bytes. -/
theorem History.frame_start_sizes (hist : History) (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none)) {j : hist.Place}
    {v : Frame.Run.Visit} (hv : (hist.pt j).visit = some v) (hstart : v.frameStart = true) :
    v.node.start.context.calldata.length < 2 ^ 63 ∧
      ∀ x ∈ Frame.Run.spine v.node.run, ∀ s, nodeSpawn x = some s →
        ∀ out, replyBytes? s.result = some out → out.length < 2 ^ 63 := by
  obtain ⟨r, hrun, root, hr, hn, _⟩ := hist.frame_start_mem_roots hcov hv hstart
  exact (hist.root_frame_inputs hcov hrun hr hn).2.2

end Jaune

namespace Blanc.Chain

open Jaune

private theorem eventsFrom_kept_finished {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept start : Bool) (enclosing : List CallContext)
    (counter : Nat) (hfinish : kept = true → Frame.rawFinished out = true) {v : Frame.Run.Visit}
    (hv : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept start enclosing counter)
    (hk : v.kept = true) : Frame.rawFinished v.node.exit = true := by
  cases t with
  | halt | callDoneEnd =>
    simp only [Frame.Run.eventsFrom, List.mem_singleton, Frame.Run.Event.visit.injEq] at hv
    cases hv
    exact hfinish hk
  | next _ rest | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv
      exact hfinish hk
    · exact eventsFrom_kept_finished rest _ _ _ _ _ hfinish hv hk
  | callRan _ _ child _ rest =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv
      exact hfinish hk
    · rcases List.mem_append.mp hv with hv | hv
      · exact eventsFrom_kept_finished child _ _ _ _ _
          (fun h => Frame.finished_of_settlementCommits (Bool.and_eq_true_iff.mp h).2) hv hk
      · rcases List.mem_cons.mp hv with hv | hv
        · cases hv
        · exact eventsFrom_kept_finished rest _ _ _ _ _ hfinish hv hk
  | callRanEnd _ _ child _ =>
    rw [Frame.Run.eventsFrom] at hv
    rcases List.mem_cons.mp hv with hv | hv
    · cases hv
      exact hfinish hk
    · rcases List.mem_append.mp hv with hv | hv
      · exact eventsFrom_kept_finished child _ false _ _ _ (fun h => nomatch h) hv hk
      · have hexit := List.mem_singleton.mp hv
        cases hexit
termination_by sizeOf t

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- The frame at a kept visit of a committing root finished. -/
theorem History.kept_visit_finished (hist : History) {j : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some v) (hk : v.kept = true) (hc : (hist.pt j).rootCommits = true) :
    Frame.rawFinished v.node.exit = true := by
  obtain ⟨_, _, _, root, _, _, he, hroot⟩ := place_in_root hist j.val (hist.pt j) v (getElem?_pt hist j) hv
  exact eventsFrom_kept_finished root.run [] true true [] 0
    (fun _ => Frame.finished_of_settlementCommits (hroot.symm.trans hc)) (List.mem_of_getElem? he) hk

end Jaune

/-!
# Calls and what their code did

This view records an instruction before it executes and a call with its entry and resumed
worlds. The interior of a call is present only when it ran code and succeeded. Preservation
rules carry an invariant through frames, recorded block bodies and a history from a selected
block end.
-/

namespace Blanc.Chain.CallView

open Jaune

/-- **A call**, as a call tracer shows it. -/
structure Call where
  /-- The call context of the code that made the call; none for a transaction's own top-level
  call and for a system call. -/
  caller : Option CallContext
  /-- What was sent: a call or a creation, and the context the callee runs in (sender, recipient,
  value, input, whether static). -/
  message : Message
  /-- Whether the callee's code ran. A precompile, an account with no code, and a creation with
  empty code complete at once, and so does a call refused on entry. -/
  ranCode : Bool
  /-- The world the call starts in: the caller's, with the call's value moved. -/
  start : World
  /-- How the call ended: success with its output and world, a revert, or a failure. -/
  result : Except Fault Frame.Result

/-- A result is a success. -/
def succeeded : Except Fault Frame.Result → Bool
  | .ok (.success ..) => true
  | _ => false

/-- **One thing a call's code did.** -/
inductive Item where
  /-- It was about to execute an instruction: the program counter, call context and machine
  state. -/
  | step (before : Frame.Running)
  /-- It made a call. `inside` is what the callee's code did, in order; it is empty when the
  callee's code did not run, and when the call did not succeed, since nothing it did is left.
  `after` is the world in the caller's resumed state, after the call result and any
  effects of returning have been applied. -/
  | call (call : Call) (inside : List Item) (after : World)

/-- **What a frame's code did**, in order, for a frame that succeeds. Each instruction is an item,
and an instruction that makes a call is followed by that call. -/
def did {r e} (t : Frame.Run r e) : List Item :=
  match t with
  | .stop _ => []
  | .halt _ => [.step r]
  | .next _ rest => .step r :: did rest
  | .callDone (child := f) (result := res) (state := s) _ _ _ rest =>
    .step r :: .call ⟨some r.context, f.message, false, f.enteredWorld, res⟩ [] s.world :: did rest
  | .callRan (child := f) (cr := cr) (raw := raw) (state := s) _ _ child _ rest =>
    let res := raw >>= settle f
    .step r :: .call ⟨some r.context, f.message, true, cr.state.world, res⟩
        (if succeeded res then did child else []) s.world :: did rest
  -- The caller fails taking the call's reply. This ends a frame that fails, which is in no trace.
  | .callDoneEnd .. | .callRanEnd .. => [.step r]
termination_by sizeOf t

/-- **A top-level call**: a transaction's own call, or a system call. -/
def rootDid (root : TopLevel.Execution) : Item :=
  .call ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩
    (if succeeded root.settled then did root.run else []) (settledWorld root)

/-- **What a frame's code tried**, in order, for a frame that succeeds or fails: everything, kept
or not, as a call tracer shows it. It is `did`, except that what a callee's code did is listed
also when the call failed.

`did` lists what was kept, which is what a statement about the state needs. A statement that
something succeeds asks things of the calls made on the way, and has to ask them also of an
execution that fails; it reads those calls here, through `keeping`.

When the caller fails taking a call's reply, the call is still listed, with the world it started
in as the world after it: the caller's frame fails there, and nothing after it is kept. -/
def tried {r e} (t : Frame.Run r e) : List Item :=
  match t with
  | .stop _ => []
  | .halt _ => [.step r]
  | .next _ rest => .step r :: tried rest
  | .callDone (child := f) (result := res) (state := s) _ _ _ rest =>
    .step r :: .call ⟨some r.context, f.message, false, f.enteredWorld, res⟩ [] s.world :: tried rest
  | .callRan (child := f) (cr := cr) (raw := raw) (state := s) _ _ child _ rest =>
    .step r :: .call ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
        (tried child) s.world :: tried rest
  | .callDoneEnd (child := f) (result := res) _ _ _ =>
    [.step r, .call ⟨some r.context, f.message, false, f.enteredWorld, res⟩ [] f.enteredWorld]
  | .callRanEnd (child := f) (cr := cr) (raw := raw) _ _ child _ =>
    [.step r, .call ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
        (tried child) cr.state.world]
termination_by sizeOf t

open Classical in
/-- **What was tried, with what failed calls did left out, except in the callees `followed`
names.** Inside a call to a callee `followed` names, what its code did stays listed whether or not
the call succeeded, and is treated the same way. Inside any other call, what its code did stays
listed only if the call succeeded, and there nothing a failed call did is listed at all.

So with no callee followed this lists what was kept, and with every callee followed it lists
everything. -/
noncomputable def keeping : (CallContext → Prop) → List Item → List Item
  | _, [] => []
  | followed, .step before :: rest => .step before :: keeping followed rest
  | followed, .call made inside after :: rest =>
    .call made (if followed made.message.context then keeping followed inside
        else if succeeded made.result then keeping (fun _ => False) inside else []) after ::
      keeping followed rest

/-- **A top-level call, with what it tried**: as `rootDid`, but what its code did is listed
whether or not the call succeeded, and so is what the code of the callees `followed` names did
(`keeping`). -/
noncomputable def rootTried (followed : CallContext → Prop) (root : TopLevel.Execution) : Item :=
  .call ⟨none, root.frame.message, true, root.running.state.world, root.settled⟩
    (keeping followed (tried root.run)) (settledWorld root)

/-- **What a block did**: its top-level calls that ran code, in order. -/
def blockDid {cfg : ChainConfig} (r : Block.Run cfg) : List Item :=
  r.body.executions.map rootDid

/-- **Everything that happened, nested calls included, in the order it started.** Each
instruction is listed where it ran; each call is listed when it starts, just before what its own
code did, and that code's calls the same way. It is the case of `everywhereBy` in which no call is
listed late (`everywhereBy_never`). -/
def everywhere : List Item → List Item
  | [] => []
  | .step before :: rest => .step before :: everywhere rest
  | .call call inside after :: rest => .call call inside after :: (everywhere inside ++ everywhere rest)

/-- **A list split just after its first call**: the items up to and including that call, and
the items after it. -/
def splitAfterFirstCall : List Item → List Item × List Item
  | [] => ([], [])
  | .step before :: rest =>
    let (upTo, after) := splitAfterFirstCall rest
    (.step before :: upTo, after)
  | .call made inside after :: rest => ([.call made inside after], rest)

theorem splitAfterFirstCall_size (items : List Item) :
    sizeOf (splitAfterFirstCall items).1 ≤ sizeOf items ∧
      sizeOf (splitAfterFirstCall items).2 ≤ sizeOf items := by
  induction items with
  | nil => simp [splitAfterFirstCall]
  | cons item rest ih =>
    cases item with
    | step before => simp only [splitAfterFirstCall, List.cons.sizeOf_spec]; omega
    | call made inside after =>
      have : 1 ≤ sizeOf rest := by cases rest <;> simp <;> omega
      simp only [splitAfterFirstCall, List.cons.sizeOf_spec, List.nil.sizeOf_spec]; omega

/-- **Everything that happened, nested calls included, as one list in time order.**

Read what code did as a timeline. Each instruction is listed where it ran. Each call is listed
once, at one moment, and what its own code did follows from there. The only choice is *which
moment* a call is listed at:

* normally, the moment it starts: the call comes just before what its code did. With no call
  treated otherwise this is `everywhere`, the order things started in (`everywhereBy_never`);
* for a call that `late` picks out, the moment its first call returns: the call comes just after
  that first call and what it did. For the Uniswap v4 manager, `late` picks out a swap, donation or
  liquidity call whose hook's before-callback runs first, because the manager reads and changes
  the pool only once that callback has returned; that is when such a call takes effect.

Nothing is left out and nothing is listed twice: only the place of those calls changes. -/
def everywhereBy (late : Call → List Item → Bool) : List Item → List Item
  | [] => []
  | .step before :: rest => .step before :: everywhereBy late rest
  | .call made inside after :: rest =>
    if late made inside then
      everywhereBy late (splitAfterFirstCall inside).1 ++
        .call made inside after :: everywhereBy late (splitAfterFirstCall inside).2 ++
          everywhereBy late rest
    else
      .call made inside after :: (everywhereBy late inside ++ everywhereBy late rest)
termination_by items => sizeOf items
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := (splitAfterFirstCall_size inside).1; omega)
    | (have := (splitAfterFirstCall_size inside).2; omega)

/-- **Where no call is listed late, the walk is `everywhere`.** -/
theorem everywhereBy_never : ∀ items : List Item, everywhereBy (fun _ _ => false) items = everywhere items
  | [] => by rw [everywhereBy, everywhere]
  | .step before :: rest => by rw [everywhereBy, everywhere, everywhereBy_never rest]
  | .call made inside after :: rest => by
    rw [everywhereBy, everywhere]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [everywhereBy_never inside, everywhereBy_never rest]
termination_by items => sizeOf items

/-- The flattened items contributed at one spine node. A call contributes its own item and
its retained child items, before the caller's next instruction. -/
def nodeItems (n : Frame.Run.Node) : List Item :=
  everywhere ((did n.run).take
    (match n.head with
     | .callDone .. | .callRan .. => 2
     | _ => 1))

/-- Flattening a frame's view is the concatenation of the items at the nodes of its spine. -/
theorem everywhere_did_eq_spine {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) :
    everywhere (did t) = (Frame.Run.spine t).flatMap nodeItems := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (exited : e = .exit out), everywhere (did t) = (Frame.Run.spine (exited ▸ t)).flatMap nodeItems
    from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out exited; cases exited
  | halt stepped | callDoneEnd stepped entered returned | callRanEnd stepped entered child returned ihChild =>
    intro out exited
    cases exited
    simp only [Frame.Run.spine, List.flatMap_cons, List.flatMap_nil, List.append_nil, nodeItems,
      Frame.Run.Node.head, did, List.take_succ_cons, List.take_zero]
  | next stepped rest ih =>
    intro out exited
    cases exited
    simp only [Frame.Run.spine, List.flatMap_cons, nodeItems, Frame.Run.Node.head, did,
      List.take_succ_cons, List.take_zero, everywhere, List.singleton_append]
    rw [← ih out rfl]
  | callDone stepped entered returned rest ih =>
    intro out exited
    cases exited
    simp only [Frame.Run.spine, List.flatMap_cons, nodeItems, Frame.Run.Node.head, did,
      List.take_succ_cons, List.take_zero, everywhere, List.nil_append, List.cons_append]
    rw [← ih out rfl]
  | callRan stepped entered child returned rest ihChild ihRest =>
    intro out exited
    cases exited
    simp only [Frame.Run.spine, List.flatMap_cons, nodeItems, Frame.Run.Node.head, did,
      List.take_succ_cons, List.take_zero, everywhere, List.append_nil, List.cons_append, List.append_assoc]
    rw [← ihRest out rfl]

/-- The worlds an item shows: the one an instruction is about to execute in; the one a call
starts in and the one its caller finds when it is over. -/
def Item.worlds : Item → List World
  | .step before => [before.state.world]
  | .call made _ after => [made.start, after]

/-- **What the blocks after `m` through `n` did**: every item, with the items inside its calls,
in order. -/
def didAfter (hist : History) (m n : Nat) : List Item :=
  ((hist.runs.take (n + 1)).drop (m + 1)).flatMap fun r => everywhere (blockDid r)

/-- The items of a list still occur when its successful call interiors are included. -/
theorem mem_everywhere {item : Item} {items : List Item} (member : item ∈ items) :
    item ∈ everywhere items := by
  induction items with
  | nil => exact (List.not_mem_nil member).elim
  | cons head tail ih =>
    rcases List.mem_cons.mp member with here | later
    · subst head
      cases item <;> rw [everywhere] <;> exact List.mem_cons_self
    · cases head with
      | step before =>
        rw [everywhere]
        exact List.mem_cons_of_mem _ (ih later)
      | call made inside after =>
        rw [everywhere]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih later))

/-- Every spine instruction of an exited frame occurs in that frame's own view. Whether
the frame's view is retained is decided by its enclosing call. -/
theorem spine_step_mem_did {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (n : Frame.Run.Node) (member : n ∈ Frame.Run.spine t) :
    .step n.start ∈ did t := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (exited : e = .exit out), ∀ n ∈ Frame.Run.spine (exited ▸ t), .step n.start ∈ did t from
    aux t out rfl n member
  intro r e t
  induction t with
  | stop => intro out exited; cases exited
  | halt step | callDoneEnd step entered returned =>
    intro out exited n member
    cases exited
    rw [Frame.Run.spine, List.mem_singleton] at member
    subst n
    rw [did]
    exact List.mem_cons_self
  | callRanEnd step entered child returned childIH =>
    intro out exited n member
    cases exited
    rw [Frame.Run.spine, List.mem_singleton] at member
    subst n
    rw [did]
    exact List.mem_cons_self
  | next step rest ih =>
    intro out exited n member
    cases exited
    rw [Frame.Run.spine] at member
    rw [did]
    rcases List.mem_cons.mp member with rfl | later
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih out rfl n later)
  | callDone step entered returned rest ih | callRan step entered child returned rest childIH ih =>
    intro out exited n member
    cases exited
    rw [Frame.Run.spine] at member
    rw [did]
    rcases List.mem_cons.mp member with rfl | later
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih out rfl n later))

/-- The remaining view of a spine node is included in its frame's view. -/
theorem everywhere_of_spine {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {n : Frame.Run.Node} (member : n ∈ Frame.Run.spine t) :
    ∀ item ∈ everywhere (did n.run), item ∈ everywhere (did t) := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (exited : e = .exit out), ∀ n ∈ Frame.Run.spine (exited ▸ t),
        ∀ item ∈ everywhere (did n.run), item ∈ everywhere (did t) from aux t out rfl n member
  intro r e t
  induction t with
  | stop => intro out exited; cases exited
  | halt stepped | callDoneEnd stepped entered returned | callRanEnd stepped entered child returned childIH =>
    intro out exited n member item seen
    cases exited
    rw [Frame.Run.spine, List.mem_singleton] at member
    subst n
    exact seen
  | next stepped rest ih =>
    intro out exited n member item seen
    cases exited
    rw [Frame.Run.spine] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact seen
    · rw [did, everywhere]
      exact List.mem_cons_of_mem _ (ih out rfl n later item seen)
  | callDone stepped entered returned rest ih =>
    intro out exited n member item seen
    cases exited
    rw [Frame.Run.spine] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact seen
    · simp only [did, everywhere, List.nil_append]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih out rfl n later item seen))
  | callRan stepped entered child returned rest childIH ih =>
    intro out exited n member item seen
    cases exited
    rw [Frame.Run.spine] at member
    rcases List.mem_cons.mp member with rfl | later
    · exact seen
    · simp only [did, everywhere]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_right _ (ih out rfl n later item seen)))

/-- An instruction or nested call of a successful child belongs to its parent frame's view. -/
theorem everywhere_of_keptChild {r : Frame.Running} {e : Frame.Run.End} {f : Frame}
    {pending : Pending} {pc : Nat} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {s : Frame.State}
    (stepped : step r = .ok (.spawn f pending pc)) (entered : enter f = .run cr)
    (child : Frame.Run cr (.exit raw))
    (returned : resumeCaller r.context.block.rules f pending (raw >>= settle f) = .ok s)
    (rest : Frame.Run ⟨pc, r.context, s⟩ e) (kept : succeeded (raw >>= settle f) = true) :
    ∀ item ∈ everywhere (did child),
      item ∈ everywhere (did (Frame.Run.callRan stepped entered child returned rest)) := by
  intro item seen
  simp only [did, everywhere, ite_eq_left kept]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ seen))

/-- The preservation rules needed to carry an instruction invariant through a frame. Interior
observations and the exit invariant are available to the caller only for a successful child. -/
structure FrameCarry (At : Frame.Running → Prop) (OnExit : Except Fault Frame.Exit → Prop)
    (Seen : Item → Prop) : Prop where
  instruction : ∀ r, At r → Seen (.step r)
  halt : ∀ {r out}, step r = out.map Step.exit → At r → OnExit out
  next : ∀ {r pc state}, step r = .ok (.next pc state) → At r → At ⟨pc, r.context, state⟩
  callDone : ∀ {r f pending pc result state},
    step r = .ok (.spawn f pending pc) →
    enter f = .done result →
    resumeCaller r.context.block.rules f pending result = .ok state →
    At r →
    Seen (.call ⟨some r.context, f.message, false, f.enteredWorld, result⟩ [] state.world) ∧
      At ⟨pc, r.context, state⟩
  callEntry : ∀ {r f pending pc cr raw},
    step r = .ok (.spawn f pending pc) →
    enter f = .run cr → succeeded (raw >>= settle f) = true → At r → At cr
  callReturn : ∀ {r f pending pc cr raw state} (child : Frame.Run cr (.exit raw)),
    step r = .ok (.spawn f pending pc) →
    enter f = .run cr →
    resumeCaller r.context.block.rules f pending (raw >>= settle f) = .ok state →
    At r → (succeeded (raw >>= settle f) = true → OnExit raw) →
    Seen (.call ⟨some r.context, f.message, true, cr.state.world, raw >>= settle f⟩
      (if succeeded (raw >>= settle f) then did child else []) state.world) ∧
      At ⟨pc, r.context, state⟩
  callDoneEnd : ∀ {r f pending pc result out},
    step r = .ok (.spawn f pending pc) →
    enter f = .done result →
    resumeCaller r.context.block.rules f pending result = .error out →
    At r → OnExit out
  callRanEnd : ∀ {r f pending pc cr raw out},
    step r = .ok (.spawn f pending pc) →
    enter f = .run cr →
    resumeCaller r.context.block.rules f pending (raw >>= settle f) = .error out →
    At r → OnExit out

private def endHolds (At : Frame.Running → Prop) (OnExit : Except Fault Frame.Exit → Prop) :
    Frame.Run.End → Prop
  | .at last => At last
  | .exit out => OnExit out

/-- Carry the invariant along the frame, observing committed child interiors. In the failure
case the caller's preservation rule receives no fact from inside the child. -/
theorem FrameCarry.run {At : Frame.Running → Prop} {OnExit : Except Fault Frame.Exit → Prop}
    {Seen : Item → Prop} (rules : FrameCarry At OnExit Seen) {r e} (t : Frame.Run r e) :
    At r →
    endHolds At OnExit e ∧
      ∀ it ∈ everywhere (did t), Seen it := by
  induction t with
  | stop r =>
    intro before
    exact ⟨before, fun x hx => by simp only [did, everywhere, List.not_mem_nil] at hx⟩
  | @halt r out stepEq =>
    intro before
    refine ⟨rules.halt stepEq before, ?_⟩
    rw [did]
    simp only [everywhere, List.mem_singleton]
    intro x h
    subst x
    exact rules.instruction r before
  | @next r pc state e steps rest ih =>
    intro before
    obtain ⟨last, seen⟩ := ih (rules.next steps before)
    refine ⟨last, ?_⟩
    simp only [did, everywhere, List.forall_mem_cons]
    exact ⟨rules.instruction r before, seen⟩
  | @callDone r f pending pc result state e steps entered returned rest ih =>
    intro before
    obtain ⟨call, after⟩ := rules.callDone steps entered returned before
    obtain ⟨last, seen⟩ := ih after
    refine ⟨last, ?_⟩
    simp only [did, everywhere, List.nil_append, List.forall_mem_cons]
    exact ⟨rules.instruction r before, call, seen⟩
  | @callRan r f pending pc cr raw state e steps entered child returned rest ihChild ihRest =>
    intro before
    have inside (ok : succeeded (raw >>= settle f) = true) :=
      ihChild (rules.callEntry steps entered ok before)
    obtain ⟨call, after⟩ := rules.callReturn child steps entered returned before
      (fun ok => (inside ok).1)
    obtain ⟨last, seen⟩ := ihRest after
    refine ⟨last, ?_⟩
    simp only [did, everywhere]
    by_cases ok : succeeded (raw >>= settle f) = true
    · rw [ite_eq_left ok] at call ⊢
      simp only [List.forall_mem_cons, List.forall_mem_append]
      exact ⟨rules.instruction r before, call, (inside ok).2, seen⟩
    · rw [ite_eq_right ok] at call ⊢
      simp only [everywhere, List.nil_append, List.forall_mem_cons]
      exact ⟨rules.instruction r before, call, seen⟩
  | @callDoneEnd r f pending pc result out steps entered returned =>
    intro before
    refine ⟨rules.callDoneEnd steps entered returned before, ?_⟩
    simp only [did, everywhere, List.mem_singleton]
    intro x h
    subst x
    exact rules.instruction r before
  | @callRanEnd r f pending pc cr raw out steps entered child returned ih =>
    intro before
    refine ⟨rules.callRanEnd steps entered returned before, ?_⟩
    simp only [did, everywhere, List.mem_singleton]
    intro x h
    subst x
    exact rules.instruction r before

/-- Observe a recorded root and its retained interior. For a failed root, the rule that observes
the root receives no fact about its exit or its interior. -/
theorem FrameCarry.root {At : Frame.Running → Prop} {OnExit : Except Fault Frame.Exit → Prop}
    {Seen : Item → Prop} (rules : FrameCarry At OnExit Seen) (root : TopLevel.Execution)
    (entry : succeeded root.settled = true → At root.running)
    (observe : (succeeded root.settled = true → OnExit root.outcome) → Seen (rootDid root)) :
    ∀ item ∈ everywhere [rootDid root], Seen item := by
  have inside (ok : succeeded root.settled = true) := rules.run root.run (entry ok)
  have atRoot := observe fun ok => (inside ok).1
  by_cases ok : succeeded root.settled = true
  · unfold rootDid at atRoot ⊢
    rw [ite_eq_left ok] at atRoot ⊢
    simp only [everywhere, List.append_nil, List.forall_mem_cons]
    exact ⟨atRoot, (inside ok).2⟩
  · unfold rootDid at atRoot ⊢
    rw [ite_eq_right ok] at atRoot ⊢
    simp only [everywhere, List.nil_append, List.mem_singleton]
    rintro _ rfl
    exact atRoot

private theorem carryWithdrawalCredits {At : State → Prop}
    (credit : ∀ {s : State}, At s → ∀ address amount, At (s.addBalance address amount))
    {s : State} (initial : At s) (payments : List Withdrawal) :
    At (processWithdrawalsState s payments) := by
  change At (payments.foldl withdrawalStep s)
  refine List.foldlRecOn (motive := At) payments withdrawalStep initial (fun state kept payment _ => ?_)
  unfold withdrawalStep
  exact credit kept _ _

/-- Lift transaction, system-message and balance-credit rules to one recorded body operation.
The message rules receive the required evidence about the operation's root. -/
theorem carryRecordedOperationWithRoots {At : State → Prop} {Seen Relevant : TopLevel.Execution → Prop} {block : BlockContext}
    (credit : ∀ {s : State}, At s → ∀ address amount, At (s.addBalance address amount))
    (transaction : ∀ {s output tx index run nextOutput},
      Transaction.run block s output tx index = .ok (run, nextOutput) →
      (∀ root, run.messageResult.execution? = some root → Relevant root) →
      At s → At run.state ∧ ∀ root, run.messageResult.execution? = some root → Seen root)
    (system : ∀ {s : State} {address data run},
      SystemCall.run block s address (s.getCode address) data = .ok run →
      (∀ root, run.messageResult.execution? = some root → Relevant root) →
      At s → At run.settlement.state ∧ ∀ root, run.messageResult.execution? = some root → Seen root)
    {before after : Body.InterimResult} {op : BodyOperation} {record : Body.OperationResult}
    (ran : Body.stepRecorded block before op = .ok (record, after))
    (covered : ∀ root, record.execution? = some root → Relevant root) (initial : At before.state) :
    At after.state ∧ ∀ root, record.execution? = some root → Seen root := by
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at ran
    obtain ⟨⟨run, nextOutput⟩, accepted, ran⟩ := Except.bind_eq_ok ran
    cases ran
    exact transaction accepted covered initial
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at ran
    obtain ⟨bytes, _, ran⟩ := Except.bind_eq_ok ran
    obtain ⟨run, accepted, ran⟩ := Except.bind_eq_ok ran
    cases ran
    exact system (Except.mapError_eq_ok_iff.mp accepted) covered initial
  | requestCall kind address index =>
    simp only [Body.stepRecorded, Body.stepWith] at ran
    obtain ⟨run, accepted, ran⟩ := Except.bind_eq_ok ran
    cases ran
    unfold SystemCall.runChecked at accepted
    dsimp only at accepted
    split at accepted
    · cases accepted
    · obtain ⟨actual, executed, accepted⟩ := Except.bind_eq_ok accepted
      split at accepted
      · cases accepted
      · cases accepted
        exact system (Except.mapError_eq_ok_iff.mp executed) covered initial
  | withdrawals payments index =>
    simp only [Body.stepRecorded, Body.stepWith] at ran
    cases ran
    exact ⟨carryWithdrawalCredits credit initial payments, fun _ root => by cases root⟩
  | rewards coinbase reward payments =>
    simp only [Body.stepRecorded, Body.stepWith] at ran
    cases ran
    refine ⟨?_, fun _ root => by cases root⟩
    exact List.foldlRecOn (motive := At) payments (fun s payment => s.addBalance payment.1 payment.2.toU256)
      (credit initial coinbase reward.toU256) (fun _ kept payment _ => credit kept payment.1 payment.2.toU256)
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at ran
    obtain ⟨_, _, ran⟩ := Except.bind_eq_ok ran
    cases ran
    exact ⟨initial, fun _ root => by cases root⟩
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at ran
    cases ran
    exact ⟨initial, fun _ root => by cases root⟩
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at ran
    obtain ⟨_, _, ran⟩ := Except.bind_eq_ok ran
    cases ran
    exact ⟨initial, fun _ root => by cases root⟩

/-- Lift transaction, system-message and balance-credit rules to one recorded body operation.
Validation and receipt metadata leave the state intact and contribute no root. -/
theorem carryRecordedOperation {At : State → Prop} {Seen : TopLevel.Execution → Prop} {block : BlockContext}
    (credit : ∀ {s : State}, At s → ∀ address amount, At (s.addBalance address amount))
    (transaction : ∀ {s output tx index run nextOutput},
      Transaction.run block s output tx index = .ok (run, nextOutput) →
      At s → At run.state ∧ ∀ root, run.messageResult.execution? = some root → Seen root)
    (system : ∀ {s : State} {address data run},
      SystemCall.run block s address (s.getCode address) data = .ok run →
      At s → At run.settlement.state ∧ ∀ root, run.messageResult.execution? = some root → Seen root)
    {before after : Body.InterimResult} {op : BodyOperation} {record : Body.OperationResult}
    (ran : Body.stepRecorded block before op = .ok (record, after)) (initial : At before.state) :
    At after.state ∧ ∀ root, record.execution? = some root → Seen root :=
  carryRecordedOperationWithRoots (Relevant := fun _ => True) credit (fun h _ => transaction h)
    (fun h _ => system h) ran (fun _ _ => trivial) initial

/-- Fold the state rule for recorded body operations in order. Only operations with an entered
root contribute a root observation. The step rule sees each record in the actual list. -/
private theorem carryBodyWithMembership {At : State → Prop} {Seen : TopLevel.Execution → Prop} {block : BlockContext}
    {before final : Body.InterimResult} {ops : List BodyOperation} {records : List Body.OperationResult}
    (run : Body.runRecorded block before ops = .ok ⟨records, final⟩)
    (stepRule : ∀ {before : Body.InterimResult} {op record} {after : Body.InterimResult},
      Body.stepRecorded block before op = .ok (record, after) → record ∈ records →
      At before.state → At after.state ∧ ∀ root, record.execution? = some root → Seen root)
    (initial : At before.state) :
    At final.state ∧ ∀ root ∈ records.filterMap Body.OperationResult.execution?, Seen root := by
  induction ops generalizing before records with
  | nil =>
    unfold Body.runRecorded at run
    cases run
    exact ⟨initial, fun root h => by simp only [List.filterMap_nil, List.not_mem_nil] at h⟩
  | cons op ops ih =>
    unfold Body.runRecorded at run
    obtain ⟨⟨record, next⟩, first, rest⟩ := Except.bind_eq_ok run
    obtain ⟨⟨tail, final'⟩, tailRan, linked⟩ := Except.bind_eq_ok rest
    cases linked
    obtain ⟨after, firstSeen⟩ := stepRule first List.mem_cons_self initial
    obtain ⟨finalInv, tailSeen⟩ := ih tailRan (fun ran member => stepRule ran (List.mem_cons_of_mem _ member)) after
    refine ⟨finalInv, ?_⟩
    rw [List.filterMap_cons]
    split
    · exact tailSeen
    · rename_i root entered
      rw [List.forall_mem_cons]
      exact ⟨firstSeen root entered, tailSeen⟩

/-- Fold the state rule for recorded body operations in order. Only operations with an entered
root contribute a root observation. -/
theorem carryBody {At : State → Prop} {Seen : TopLevel.Execution → Prop} {block : BlockContext}
    (stepRule : ∀ {before : Body.InterimResult} {op record} {after : Body.InterimResult},
      Body.stepRecorded block before op = .ok (record, after) →
      At before.state → At after.state ∧ ∀ root, record.execution? = some root → Seen root)
    {before final : Body.InterimResult} {ops : List BodyOperation} {records : List Body.OperationResult}
    (run : Body.runRecorded block before ops = .ok ⟨records, final⟩)
    (initial : At before.state) :
    At final.state ∧ ∀ root ∈ records.filterMap Body.OperationResult.execution?, Seen root :=
  carryBodyWithMembership run (fun ran _ => stepRule ran) initial

/-- Carry recorded-body invariants through an accepted block. The final body state is the
committed state at the end of the block. Each step has its actual operation record. -/
theorem carryBlockWithMembership {At : State → Prop} {Seen : TopLevel.Execution → Prop} {cfg : ChainConfig}
    (r : Block.Run cfg) (initial : At r.parent.state)
    (stepRule : ∀ {before : Body.InterimResult} {op record} {after : Body.InterimResult},
      Body.stepRecorded (initBlockContext r.fork r.parent r.block.header) before op =
        .ok (record, after) → record ∈ r.body.operationResults →
      At before.state → At after.state ∧ ∀ root, record.execution? = some root → Seen root) :
    At r.post.state ∧ ∀ root ∈ r.body.executions, Seen root := by
  have run := r.run_eq
  unfold Block.runBodyRecorded at run
  obtain ⟨decoded, _, run⟩ := Except.bind_eq_ok run
  obtain ⟨⟨records, final⟩, body, run⟩ := Except.bind_eq_ok run
  have record := (Except.ok.inj run).symm
  have post := r.post_state
  rw [record] at post
  change final.state = r.post.state at post
  obtain ⟨terminal, seen⟩ := carryBodyWithMembership body (fun ran member => stepRule ran (by
    rw [record]
    exact member)) initial
  refine ⟨post ▸ terminal, ?_⟩
  unfold Block.BodyRecord.executions
  rw [record]
  exact seen

/-- Carry recorded-body invariants through an accepted block. The final body state is the
committed state at the end of the block. -/
theorem carryBlock {At : State → Prop} {Seen : TopLevel.Execution → Prop} {cfg : ChainConfig}
    (r : Block.Run cfg) (initial : At r.parent.state)
    (stepRule : ∀ {before : Body.InterimResult} {op record} {after : Body.InterimResult},
      Body.stepRecorded (initBlockContext r.fork r.parent r.block.header) before op =
        .ok (record, after) →
      At before.state → At after.state ∧ ∀ root, record.execution? = some root → Seen root) :
    At r.post.state ∧ ∀ root ∈ r.body.executions, Seen root :=
  carryBlockWithMembership r initial (fun ran _ => stepRule ran)

/-- Start at any retained block end. Carry the invariant into each later block and obtain root
observations only in blocks after the starting end. -/
theorem carryHistoryFromEnd {At : State → Prop} {Seen : TopLevel.Execution → Prop} {cfg : ChainConfig}
    {start now : BlockChain} {runs : List (Block.Run cfg)}
    (linked : IsHistory cfg start runs now)
    (preserve : ∀ r ∈ runs, At r.parent.state → At r.post.state ∧ ∀ root ∈ r.body.executions, Seen root) :
    ∀ k (hk : k < runs.length), At runs[k].post.state →
      At now.state ∧ ∀ n (hn : n < runs.length), k ≤ n →
        At runs[n].post.state ∧ (k < n → ∀ root ∈ runs[n].body.executions, Seen root) := by
  revert preserve
  induction linked with
  | refl =>
    intro _ k hk
    simp only [List.length_nil] at hk
    omega
  | @step earlierRuns last linked ih =>
    intro preserve k hk initial
    by_cases beforeLast : k < earlierRuns.length
    · have earlier := ih (fun r h => preserve r (List.mem_append_left _ h)) k beforeLast
        (by simpa only [List.getElem_append_left beforeLast] using initial)
      obtain ⟨lastInv, lastSeen⟩ := preserve last
        (List.mem_append_right earlierRuns (List.mem_singleton_self last)) earlier.1
      refine ⟨lastInv, ?_⟩
      intro n hn later
      by_cases prior : n < earlierRuns.length
      · simpa only [List.getElem_append_left prior] using earlier.2 n prior later
      · have size : (earlierRuns ++ [last]).length = earlierRuns.length + 1 := by
          rw [List.length_append, List.length_singleton]
        have atLast : n = earlierRuns.length := by omega
        simp only [List.getElem_concat_length atLast]
        exact ⟨lastInv, fun _ => lastSeen⟩
    · have size : (earlierRuns ++ [last]).length = earlierRuns.length + 1 := by
        rw [List.length_append, List.length_singleton]
      have atLast : k = earlierRuns.length := by omega
      rw [List.getElem_concat_length atLast] at initial
      refine ⟨initial, ?_⟩
      intro n hn later
      have endIndex : n = earlierRuns.length := by omega
      simp only [List.getElem_concat_length endIndex]
      exact ⟨initial, fun strict => False.elim (by omega)⟩

private theorem everywhere_append (left right : List Item) :
    everywhere (left ++ right) = everywhere left ++ everywhere right := by
  induction left with
  | nil => simp only [List.nil_append, everywhere]
  | cons head tail ih =>
    cases head <;> simp only [List.cons_append, everywhere, ih, List.append_assoc]

/-- Flatten a block's roots in their recorded order, keeping each root's retained items. -/
theorem everywhere_roots (roots : List TopLevel.Execution) :
    everywhere (roots.map rootDid) = roots.flatMap (fun root => everywhere [rootDid root]) := by
  induction roots with
  | nil => simp only [List.map_nil, everywhere, List.flatMap_nil]
  | cons root roots ih =>
    rw [List.map_cons, ← List.singleton_append, everywhere_append, ih, List.flatMap_cons]

/-- Every observation of a block belongs to the view of one of its recorded roots. -/
theorem mem_everywhere_blockDid {cfg : ChainConfig} {r : Block.Run cfg} {item : Item} :
    item ∈ everywhere (blockDid r) ↔
      ∃ root ∈ r.body.executions, item ∈ everywhere [rootDid root] := by
  rw [blockDid, everywhere_roots, List.mem_flatMap]

/-- The interior of a successful root belongs to its block's call view. -/
theorem everywhere_of_keptRoot {cfg : ChainConfig} {block : Block.Run cfg} {root : TopLevel.Execution}
    (inBlock : root ∈ block.body.executions) (kept : succeeded root.settled = true) :
    ∀ item ∈ everywhere (did root.run), item ∈ everywhere (blockDid block) := by
  intro item seen
  apply mem_everywhere_blockDid.mpr
  refine ⟨root, inBlock, ?_⟩
  simp only [rootDid, ite_eq_left kept, everywhere, List.append_nil]
  exact List.mem_cons_of_mem _ seen

/-- Every item of a history interval is retained by a block within that interval. -/
theorem mem_didAfter {hist : History} {m n : Nat} {item : Item} (seen : item ∈ didAfter hist m n) :
    ∃ (j : Nat) (hj : j < hist.runs.length), m < j ∧ j ≤ n ∧
      item ∈ everywhere (blockDid hist.runs[j]) := by
  obtain ⟨r, before, seen⟩ := List.mem_flatMap.mp seen
  obtain ⟨i, hi, atIndex⟩ := List.mem_iff_getElem.mp before
  have inTake : m + 1 + i < (hist.runs.take (n + 1)).length := by
    rw [List.length_drop] at hi
    omega
  rw [List.length_take, Nat.lt_min] at inTake
  refine ⟨m + 1 + i, inTake.2, by omega, by omega, ?_⟩
  rw [List.getElem_drop, List.getElem_take] at atIndex
  rw [atIndex]
  exact seen


/-- The items of any block strictly after the start and through the end belong to the call view
of that interval. -/
theorem mem_didAfter_of_block {hist : History} {m n j : Nat} {item : Item}
    (jIn : j < hist.runs.length) (after : m < j) (within : j ≤ n)
    (seen : item ∈ everywhere (blockDid hist.runs[j])) : item ∈ didAfter hist m n := by
  have index : (hist.runs.take (n + 1))[j]? = some hist.runs[j] := by
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem jIn]
  have dropped : ((hist.runs.take (n + 1)).drop (m + 1))[j - (m + 1)]? = some hist.runs[j] := by
    rw [List.getElem?_drop, Nat.add_sub_cancel' (by omega : m + 1 ≤ j)]
    exact index
  exact List.mem_flatMap_of_mem (List.mem_of_getElem? dropped) seen

/-- Lift a recorded-root preservation rule to the block ends and to all items of a history
interval after the starting end. -/
theorem carryHistoryItems {At : State → Prop} {Seen : Item → Prop} {hist : History}
    (preserve : ∀ r ∈ hist.runs, At r.parent.state →
      At r.post.state ∧ ∀ root ∈ r.body.executions, ∀ item ∈ everywhere [rootDid root], Seen item)
    {k n : Nat} (hk : k < hist.runs.length) (hn : n < hist.runs.length) (ordered : k ≤ n)
    (initial : At hist.runs[k].post.state) :
    At hist.runs[n].post.state ∧ ∀ item ∈ didAfter hist k n, Seen item := by
  obtain ⟨_, carry⟩ := carryHistoryFromEnd hist.isHistory preserve k hk initial
  refine ⟨(carry n hn ordered).1, ?_⟩
  intro item seen
  obtain ⟨j, hj, after, _, inBlock⟩ := mem_didAfter seen
  obtain ⟨root, inBody, inRoot⟩ := mem_everywhere_blockDid.mp inBlock
  exact (carry j hj (Nat.le_of_lt after)).2 after root inBody item inRoot

/-- The view of an empty interval has no items. -/
theorem didAfter_self (hist : History) (n : Nat) : didAfter hist n n = [] := by
  unfold didAfter
  rw [List.drop_eq_nil_of_le (List.length_take_le _ _), List.flatMap_nil]

/-- Add the next block's view at the end of the interval. -/
theorem didAfter_succ (hist : History) {m n : Nat} (ordered : m ≤ n)
    (inHistory : n + 1 < hist.runs.length) :
    didAfter hist m (n + 1) =
      didAfter hist m n ++ everywhere (blockDid hist.runs[n + 1]) := by
  have short : m + 1 ≤ (hist.runs.take (n + 1)).length := by
    rw [List.length_take_of_le (Nat.le_of_lt inHistory)]
    omega
  unfold didAfter
  rw [List.take_succ_eq_append_getElem inHistory, List.drop_append_of_le_length short,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- Consecutive records share the block end between them. -/
theorem consecutive_block_boundary {cfg : ChainConfig} {start now : BlockChain}
    {runs : List (Block.Run cfg)} (linked : IsHistory cfg start runs now) :
    ∀ i (inside : i + 1 < runs.length),
      (runs[i]'(by omega)).post = runs[i + 1].parent := by
  have terminal {first final : BlockChain} {records : List (Block.Run cfg)}
      (history : IsHistory cfg first records final) (nonempty : records.length > 0) :
      (records[records.length - 1]'(by omega)).post = final := by
    cases history with
    | refl =>
      simp only [List.length_nil] at nonempty
      omega
    | @step earlierRuns last _ =>
      rw [List.getElem_concat_length (by rw [List.length_append, List.length_singleton]; omega)]
  induction linked with
  | refl =>
    intro i inside
    simp only [List.length_nil] at inside
    omega
  | @step earlierRuns last earlier ih =>
    intro i inside
    by_cases both : i + 1 < earlierRuns.length
    · rw [List.getElem_append_left (by omega : i < earlierRuns.length), List.getElem_append_left both]
      exact ih i both
    · have length : (earlierRuns ++ [last]).length = earlierRuns.length + 1 := by
        rw [List.length_append, List.length_singleton]
      have boundary : i + 1 = earlierRuns.length := by omega
      have before : i < earlierRuns.length := by omega
      rw [List.getElem_append_left before, List.getElem_concat_length boundary]
      simpa only [show earlierRuns.length - 1 = i by omega] using terminal earlier (by omega)

end Blanc.Chain.CallView
