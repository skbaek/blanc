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

private def VisitsFrom (roots : List Root) (points : List Point) : Prop :=
  ∀ pt ∈ points, ∀ v, pt.visit = some v →
    ∃ root ∈ roots, v ∈ root.run.visits

private theorem visitsFrom_empty {roots : List Root} {points : List Point}
    (h : ∀ pt ∈ points, pt.visit = none) : VisitsFrom roots points := by
  intro pt hpt v hv
  rw [h pt hpt] at hv
  cases hv

private theorem visitsFrom_append {roots : List Root} {xs ys : List Point}
    (hx : VisitsFrom roots xs) (hy : VisitsFrom roots ys) : VisitsFrom roots (xs ++ ys) :=
  fun pt hpt => (List.mem_append.mp hpt).elim (hx pt) (hy pt)

private theorem visitsFrom_cons {roots : List Root} {pt : Point} {points : List Point}
    (hn : pt.visit = none) (h : VisitsFrom roots points) : VisitsFrom roots (pt :: points) := by
  rw [← List.singleton_append]
  exact visitsFrom_append (visitsFrom_empty fun _ hm => List.mem_singleton.mp hm ▸ hn) h

private theorem visitsFrom_rootPoints (b : Nat) {roots : List Root} {root : Root}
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

private theorem visitsFrom_topPoints (b : Nat) {roots : List Root} {run : TopLevel.Result}
    (hr : ∀ root, run.enteredRoot = some root → root ∈ roots) :
    VisitsFrom roots (topPoints b run) := by
  cases run with
  | refused => exact visitsFrom_empty fun _ h => nomatch h
  | frame f refund top =>
    unfold topPoints
    refine visitsFrom_cons rfl ?_
    cases ht : top.root with
    | none => exact visitsFrom_empty fun _ hm => List.mem_singleton.mp hm ▸ rfl
    | some r =>
      exact visitsFrom_rootPoints b (hr _ (by
        simp only [TopLevel.Result.enteredRoot, ht, Option.map_some]))

private theorem visitsFrom_txPoints (b : Nat) {roots : List Root} {run : Transaction.Result}
    (hr : ∀ root, run.message.enteredRoot = some root → root ∈ roots) :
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

private theorem visitsFrom_opsPoints (b : Nat) (roots : List Root)
    (ops : List Body.OperationResult) (state : State)
    (hr : ∀ op ∈ ops, ∀ root, op.enteredRoot = some root → root ∈ roots) :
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
    ∃ r ∈ hist.runs, ∃ root ∈ r.body.roots, v ∈ root.run.visits := by
  have hp : hist.pt j ∈ hist.points := List.get_mem _ _
  unfold History.points at hp
  rcases List.mem_cons.mp hp with htip | hp
  · rw [htip] at hv
    cases hv
  obtain ⟨⟨r, b⟩, hkb, hp⟩ := List.mem_flatMap.mp hp
  have hop := visitsFrom_opsPoints b r.body.roots r.body.operationResults r.parent.state
    (fun op hm root hr => List.mem_filterMap.mpr ⟨op, hm, hr⟩)
  have ht : VisitsFrom r.body.roots [tipPoint (b + 1) r.post.state] :=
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

private theorem topLevel_root_block {input : TopLevel.Input} {run : TopLevel.Result} {root : Root}
    (hn : input.message.context.block.rules.stateGas = none)
    (accepted : TopLevel.run input = .ok run) (entry : run.enteredRoot = some root) :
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
      have hroot := Frame.runTop_root htop
      cases hr : top.root with
      | none => simp only [TopLevel.Result.enteredRoot, hr, Option.map_none, reduceCtorEq] at entry
      | some running =>
        simp only [TopLevel.Result.enteredRoot, hr, Option.map_some, Option.some.injEq] at entry
        subst root
        rw [hr] at hroot
        cases he : enterWith ⟨message, checkpoint⟩ (Frame.mk message checkpoint).checkpoint with
        | done => rw [he] at hroot; cases hroot
        | run r =>
          rw [he] at hroot
          cases hroot
          show running.context.block = _
          obtain ⟨_, hctx, _⟩ := Frame.enterWith_run he
          rw [hctx]
          exact hb

private theorem root_noStateGas {cfg : ChainConfig} {r : Block.Run cfg} {root : Root}
    (hr : root ∈ r.body.roots) (hf : r.fork.ruleSet.stateGas = none) :
    root.running.context.block.rules.stateGas = none := by
  have hex := r.run_eq
  unfold Block.runBodyRecorded at hex
  obtain ⟨decoded, _, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨⟨ops, final⟩, hbody, hex⟩ := Except.bind_eq_ok hex
  unfold Block.BodyRecord.roots at hr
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
    ∃ r ∈ hist.runs, ∃ root ∈ r.body.roots, v.node ∈ root.run.frames ∧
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

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- At a frame-start place, calldata and every successful reply on the frame's spine are shorter
than `2 ^ 63` bytes. -/
theorem History.frame_start_sizes (hist : History) (hcov : hist.ForksSatisfy (fun f => f.ruleSet.stateGas = none)) {j : hist.Place}
    {v : Frame.Run.Visit} (hv : (hist.pt j).visit = some v) (hstart : v.frameStart = true) :
    v.node.start.context.calldata.length < 2 ^ 63 ∧
      ∀ x ∈ Frame.Run.spine v.node.run, ∀ s, nodeSpawn x = some s →
        ∀ out, replyBytes? s.result = some out → out.length < 2 ^ 63 := by
  obtain ⟨r, hrun, root, hr, hn, hs⟩ := hist.frame_start_mem_roots hcov hv hstart
  have hroots : root ∈ hist.roots := List.mem_flatMap.mpr ⟨r, hrun, hr⟩
  refine ⟨hist.frames_calldata_length_lt_two_pow_63 hroots hn hs, ?_⟩
  intro x hx s hspawn out hout
  obtain ⟨res, hres, rfl⟩ := replyBytes_result hout
  apply hist.frames_spine_childResult_output_length_lt_two_pow_63 hroots hn hs hx
  rw [← nodeSpawn_childResult, hspawn, Option.map_some, hres]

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
