import Blanc.Chain.CodeHistoryEventOrder
import Blanc.Chain.CodeHistoryNoDeletion
import Blanc.Uniswap.V4.Proof.OwedCodeRoot

/-!
# A quiet cut in a frame's event list

A quiet cut already has the deployed code and cannot be inside a manager frame.
Every active child from the cut outward commits, so its successful world, not
its earlier checkpoint, supplies that frame's continuation.
-/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain Blanc.Lift

/-- The stored code and the executing code observed at a history point. -/
def PointManagerCode (pt : Point) : Prop :=
  pt.world.state.getCode manager = managerCode ∧
    ∀ v, pt.visit = some v → RunsAs manager v.node.start.context = true →
      v.node.start.context.code = managerCode ∧ NoDelegateOrDestruct v.node

/-- Every point in this part of the history carries the code assertion. -/
def ManagerCodePoints (pts : List Point) : Prop :=
  ∀ pt ∈ pts, PointManagerCode pt

theorem managerCodePoints_cons {pt : Point} {pts : List Point}
    (hpt : PointManagerCode pt) (hs : ManagerCodePoints pts) :
    ManagerCodePoints (pt :: pts) :=
  fun p hp => (List.mem_cons.mp hp).elim (fun h => h ▸ hpt) (hs p)

theorem managerCodePoints_append {ps qs : List Point}
    (hp : ManagerCodePoints ps) (hq : ManagerCodePoints qs) : ManagerCodePoints (ps ++ qs) :=
  fun pt hm => (List.mem_append.mp hm).elim (hp pt) (hq pt)

/-- A raw exit carries the code and no pending manager deletion on each state-bearing outcome. -/
def ManagerRawCode (out : Except Fault Frame.Exit) : Prop :=
  ∀ e, out = .ok e → e.state.world.state.getCode manager = managerCode ∧
    manager ∉ e.state.selfDestructs

/-- A whole frame whose entry has stored code, an appropriate executing context, and no manager
deletion carries the code in all its events and to its raw exit. -/
theorem frame_points_manager_code {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none)
    (hcode : r.state.world.state.getCode manager = managerCode)
    (hnd : manager ∉ r.state.selfDestructs)
    (hctx : r.context.recipient = manager → r.context.code = managerCode)
    (hsafe : ManagerSpineSafe ⟨r, out, t⟩)
    (b : Nat) (c : Bool) (outer : List (List Address)) (path : List Nat)
    (kept start : Bool) (enc : List CallContext) (counter : Nat) :
    ManagerRawCode out ∧
      ManagerCodePoints (eventPoints b c outer (Frame.Run.eventsFrom t path kept start enc counter)) := by
  have visits {v : Frame.Run.Visit}
      (hv : Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept start enc counter)
      (ha : v.node.start.context.recipient = manager) :=
    frame_visit_manager_code t hn hcode hctx hsafe path kept start enc counter hv ha
  obtain ⟨raw, codes⟩ := frame_events_keep_code t managerCode_size_ne hcode path kept start enc counter
  have del := frame_raw_noDeletion t hn hnd path kept start enc counter
    (fun _ hv ha => (visits hv ha).2.1)
  refine ⟨fun e he => ⟨raw e he, del e he⟩, ?_⟩
  intro pt hp
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨o, ev, he, rfl⟩ := eventPoints_getElem b c _ outer i pt hi
  refine ⟨codes ev (List.mem_of_getElem? he) b c o, ?_⟩
  intro v hv ha
  cases ev with
  | visit u =>
    change some u = some v at hv
    cases hv
    exact visits (List.mem_of_getElem? he) (beq_iff_eq.mp ha)
  | exit u =>
    unfold eventPoint at hv
    dsimp only at hv
    split at hv <;> cases hv

private theorem noManager_context_safe {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hne : r.context.recipient ≠ manager) :
    ManagerSpineSafe ⟨r, out, t⟩ :=
  fun n hm ha => False.elim (hne ((congrArg CallContext.recipient (spine_context t n hm)).symm.trans ha))

private theorem frame_points_of_quiet_head {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hn : r.context.block.rules.stateGas = none)
    (b : Nat) (c : Bool) (outer : List (List Address)) (path : List Nat)
    (kept start : Bool) (enc : List CallContext) (counter : Nat)
    (h : Quiet manager
      (eventPoint b c outer (.visit ⟨⟨r, out, t⟩, path, kept, start, enc⟩)).1)
    (hc : r.state.world.state.getCode manager = managerCode) :
    (kept && c) = true ∧ (∀ ctx ∈ r.context :: enc, ctx.recipient ≠ manager) ∧
      manager ∉ outer.flatten ∧ ManagerRawCode out ∧
      ManagerCodePoints (eventPoints b c outer (Frame.Run.eventsFrom t path kept start enc counter)) := by
  obtain ⟨hk, hopens, hdel⟩ := h
  obtain ⟨del, outerDel⟩ := not_mem_selfDestructs_of_append (s := r.state) (outer := outer) hdel
  have hne := hopens r.context List.mem_cons_self
  obtain ⟨raw, points⟩ := frame_points_manager_code t hn hc del
    (fun ha => (hne ha).elim) (noManager_context_safe t hne) b c outer path kept start enc counter
  exact ⟨hk, hopens, outerDel, raw, points⟩

private theorem resume_quiet_child_keeps_code {r cr : Frame.Running} {f : Frame} {p : Pending}
    {pc : Nat} {raw : Except Fault Frame.Exit} {s : Frame.State}
    (hs : step r = .ok (.spawn f p pc)) (he : enter f = .run cr)
    (hn : r.context.block.rules.stateGas = none)
    (hres : resumeCaller r.context.block.rules f p (raw >>= settle f) = .ok s)
    (hcommit : Frame.settlementCommits f raw = true)
    (hne : cr.context.recipient ≠ manager) (hdel : manager ∉ f.checkpoint.selfDestructs)
    (hraw : ManagerRawCode raw) :
    s.world.state.getCode manager = managerCode ∧ manager ∉ s.selfDestructs := by
  obtain ⟨out, gas, meter, w, sub, trail, hresult⟩ := Frame.settlementCommits_iff.mp hcommit
  change raw >>= settle f = .ok (.success out gas meter w sub trail) at hresult
  obtain ⟨e, hexit, hsettle⟩ := Except.bind_eq_ok hresult
  have hdep : f.message.kind = .call ∨ f.message.context.recipient ≠ manager :=
    .inr (by rwa [← Frame.enter_run_context he])
  have hchildCode := ((settle_world hsettle).2 manager hdep).code.trans (hraw _ hexit).1
  have hfork := (step_spawn_enter_context hs he).1
  have hfn : f.message.context.block.rules.stateGas = none := by
    rw [← Frame.enter_run_context he, hfork]
    exact hn
  constructor
  · obtain ⟨res, hr, hw⟩ := resumeCaller_ok_world hres
    rw [hresult, Except.ok.injEq] at hr
    subst res
    rw [hw]
    exact hchildCode
  · exact resumeCaller_noDelete hres hdel (fun _ _ _ _ _ _ h => by
      rw [hresult] at h
      cases h
      rw [settle_success_deletions hfn hsettle]
      exact (hraw _ hexit).2)

/-- A quiet event cut carries manager code through the rest of its frame. It also certifies the
absence of open manager contexts and pending manager deletions in its ancestor checkpoints. -/
theorem frame_quiet_manager_suffix {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (hn : r.context.block.rules.stateGas = none)
    (b : Nat) (c : Bool) (outer : List (List Address)) (path : List Nat)
    (kept start : Bool) (enc : List CallContext) (counter : Nat)
    (finish : (kept && c) = true → Frame.rawFinished out = true)
    {i : Nat} {pt : Point}
    (hi : (eventPoints b c outer (Frame.Run.eventsFrom t path kept start enc counter))[i]? = some pt)
    (hq : Quiet manager pt) (hc : pt.world.state.getCode manager = managerCode) :
    (kept && c) = true ∧ (∀ ctx ∈ r.context :: enc, ctx.recipient ≠ manager) ∧
      manager ∉ outer.flatten ∧ ManagerRawCode out ∧
      ManagerCodePoints ((eventPoints b c outer (Frame.Run.eventsFrom t path kept start enc counter)).drop i) := by
  cases i with
  | zero =>
    have head : pt = (eventPoint b c outer (.visit ⟨⟨r, out, t⟩, path, kept, start, enc⟩)).1 := by
      cases t <;> simp only [Frame.Run.eventsFrom, eventPoints, List.getElem?_cons_zero,
        Option.some.injEq] at hi <;> exact hi.symm
    subst pt
    exact frame_points_of_quiet_head t hn b c outer path kept start enc counter hq hc
  | succ i =>
    cases t with
    | halt | callDoneEnd =>
      simp only [Frame.Run.eventsFrom, eventPoints, List.getElem?_cons_succ, List.getElem?_nil,
        reduceCtorEq] at hi
    | next hs rest =>
      simp only [Frame.Run.eventsFrom, eventPoints, List.getElem?_cons_succ, List.drop_succ_cons] at hi ⊢
      exact frame_quiet_manager_suffix rest hn b c outer path kept false enc counter finish hi hq hc
    | callDone hs he hres rest =>
      simp only [Frame.Run.eventsFrom, eventPoints, List.getElem?_cons_succ, List.drop_succ_cons] at hi ⊢
      exact frame_quiet_manager_suffix rest hn b c outer path kept false enc (counter + 1) finish hi hq hc
    | @callRan _ f p pc cr raw s _ hs he child hres rest =>
      rw [Frame.Run.eventsFrom, eventPoints, List.getElem?_cons_succ] at hi
      rw [Frame.Run.eventsFrom, eventPoints, List.drop_succ_cons]
      let childEvents := Frame.Run.eventsFrom child (path ++ [counter]) (kept && Frame.settlementCommits f raw)
        true (r.context :: enc) 0
      let childOuter := selfDestructsOf f.checkpoint :: outer
      let childPoints := eventPoints b c childOuter childEvents
      let here : Frame.Run.Visit := ⟨⟨r, out, .callRan hs he child hres rest⟩, path, kept, start, enc⟩
      let returnPoint := (eventPoint b c childOuter (.exit here)).1
      let restPoints := eventPoints b c outer (Frame.Run.eventsFrom rest path kept false enc (counter + 1))
      have horder : eventPoints b c childOuter
          (childEvents ++ .exit here :: Frame.Run.eventsFrom rest path kept false enc (counter + 1)) =
          childPoints ++ returnPoint :: restPoints := by
        rw [eventPoints_append, outerAfter_frame child]
        rfl
      change (eventPoints b c childOuter
        (childEvents ++ .exit here :: Frame.Run.eventsFrom rest path kept false enc (counter + 1)))[i]? =
        some pt at hi
      change _ ∧ _ ∧ _ ∧ _ ∧ ManagerCodePoints
        ((eventPoints b c childOuter
          (childEvents ++ .exit here :: Frame.Run.eventsFrom rest path kept false enc (counter + 1))).drop i)
      rw [horder] at hi ⊢
      have continue_frame (hctx : ∀ ctx ∈ r.context :: enc, ctx.recipient ≠ manager)
          (hcs : s.world.state.getCode manager = managerCode)
          (hds : manager ∉ s.selfDestructs) :
          ManagerRawCode out ∧ ManagerCodePoints (returnPoint :: restPoints) := by
        have hne := hctx r.context List.mem_cons_self
        obtain ⟨hraw, hrest⟩ := frame_points_manager_code rest hn hcs hds (fun ha => (hne ha).elim)
          (noManager_context_safe rest hne) b c outer path kept false enc (counter + 1)
        exact ⟨hraw, managerCodePoints_cons ⟨hcs, fun _ hv => nomatch hv⟩ hrest⟩
      rcases drop_at_append hi with ⟨hi', hdrop⟩ | ⟨hi', hdrop⟩
      · have hn' : cr.context.block.rules.stateGas = none := (step_spawn_enter_context hs he).1 ▸ hn
        obtain ⟨hk, hctx, hout, hraw, hpts⟩ := frame_quiet_manager_suffix child hn' b c childOuter
          (path ++ [counter]) (kept && Frame.settlementCommits f raw) true (r.context :: enc) 0
          (fun h => Frame.raw_commits_of_settlementCommits ((Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2))
          hi' hq hc
        have hk1 := Bool.and_eq_true_iff.mp hk
        have hk2 := Bool.and_eq_true_iff.mp hk1.1
        have ⟨hdel, houter⟩ := not_mem_selfDestructs_of_append (s := f.checkpoint) (outer := outer) hout
        have hparent := fun ctx hm => hctx ctx (List.mem_cons_of_mem _ hm)
        obtain ⟨hcs, hds⟩ := resume_quiet_child_keeps_code hs he hn hres hk2.2
          (hctx _ List.mem_cons_self) hdel hraw
        obtain ⟨hraw', hrest⟩ := continue_frame hparent hcs hds
        rw [hdrop]
        exact ⟨Bool.and_eq_true_iff.mpr ⟨hk2.1, hk1.2⟩, hparent, houter, hraw',
          managerCodePoints_append hpts hrest⟩
      · rw [hdrop]
        cases hnth : i - childPoints.length with
        | zero =>
          rw [hnth, List.getElem?_cons_zero, Option.some.injEq] at hi'
          subst pt
          obtain ⟨hk, hctx, hd⟩ := hq
          obtain ⟨hd, hout⟩ := not_mem_selfDestructs_of_append (s := s) (outer := outer) hd
          obtain ⟨hraw, hpts⟩ := continue_frame hctx hc hd
          exact ⟨hk, hctx, hout, hraw, hpts⟩
        | succ j =>
          rw [hnth, List.getElem?_cons_succ] at hi'
          rw [List.drop_succ_cons]
          exact frame_quiet_manager_suffix rest hn b c outer path kept false enc (counter + 1)
            finish hi' hq hc
    | @callRanEnd _ f _ _ cr raw _ hs he child hres =>
      rw [Frame.Run.eventsFrom, eventPoints, List.getElem?_cons_succ] at hi
      rw [Frame.Run.eventsFrom, eventPoints, List.drop_succ_cons]
      let childEvents := Frame.Run.eventsFrom child (path ++ [counter]) false true (r.context :: enc) 0
      let childOuter := selfDestructsOf f.checkpoint :: outer
      let here : Frame.Run.Visit := ⟨⟨r, out, .callRanEnd hs he child hres⟩, path, kept, start, enc⟩
      let returnPoint := (eventPoint b c childOuter (.exit here)).1
      have horder : eventPoints b c childOuter (childEvents ++ [.exit here]) =
          eventPoints b c childOuter childEvents ++ [returnPoint] := by
        rw [eventPoints_append, outerAfter_frame child]
        rfl
      change (eventPoints b c childOuter (childEvents ++ [.exit here]))[i]? = some pt at hi
      rw [horder] at hi
      rcases drop_at_append hi with ⟨hi', _⟩ | ⟨hi', _⟩
      · have hn' : cr.context.block.rules.stateGas = none := (step_spawn_enter_context hs he).1 ▸ hn
        have bad := (frame_quiet_manager_suffix child hn' b c childOuter
          (path ++ [counter]) false true (r.context :: enc) 0 (fun h => nomatch h) hi' hq hc).1
        cases bad
      · have hp := List.mem_singleton.mp (List.mem_of_getElem? hi')
        have hk : (kept && c) = true := by
          rw [hp] at hq
          exact hq.1
        have hf := finish hk
        obtain ⟨bytes, s, hout⟩ : ∃ bytes s, out = .ok (.finished bytes s) := by
          cases out with
          | error => cases hf
          | ok e =>
            cases e with
            | finished bytes s => exact ⟨bytes, s, rfl⟩
            | reverted | halted => cases hf
        rw [hout] at hres
        unfold resumeCaller at hres
        split at hres
        · cases hres
        · split at hres <;> cases hres
termination_by sizeOf t

end Blanc.V4.Proof.Owed
