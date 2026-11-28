import Blanc.Chain.SegmentBridgeRoot
import Blanc.Chain.SpineNodes

/-! The event after a child call or a finishing visit, with the actual frame paths. -/

namespace Blanc.Chain

open Jaune

/-- The successor of a call that enters code is the child's first visit. A kept finishing
visit either ends this run's event list or precedes a kept caller's return. -/
structure VisitFollowing (events : List Frame.Run.Event) (path : List Nat)
    (j : Nat) (v : Frame.Run.Visit) : Prop where
  child : ∀ f cr raw pc s, v.node.head = .callRan f cr raw pc s →
    ∃ w, events[j + 1]? = some (.visit w) ∧ w.frameStart = true ∧
      w.kept = (v.kept && Frame.settlementCommits f raw) ∧ v.path.length < w.path.length
  finish : v.kept = true → IsFinishNode v.node = true →
    (j + 1 = events.length ∧ v.path = path) ∨
      ∃ w, events[j + 1]? = some (.exit w) ∧ w.kept = true ∧ w.path.length < v.path.length

private theorem VisitFollowing.prepend {E : List Frame.Run.Event} {path : List Nat}
    {j : Nat} {v : Frame.Run.Visit} (h : VisitFollowing E path j v) (pre : List Frame.Run.Event) :
    VisitFollowing (pre ++ E) path (pre.length + j) v := by
  have shift (ev : Frame.Run.Event) (he : E[j + 1]? = some ev) :
      (pre ++ E)[pre.length + j + 1]? = some ev := by
    rw [show pre.length + j + 1 = (j + 1) + pre.length by omega, getElem?_append_shift]
    exact he
  refine ⟨fun f cr raw pc s hh => ?_, fun hv hf => ?_⟩
  · obtain ⟨w, hw, hfs, hk, hp⟩ := h.child f cr raw pc s hh
    exact ⟨w, shift _ hw, hfs, hk, hp⟩
  · rcases h.finish hv hf with ⟨hend, hp⟩ | ⟨w, hw, hk, hp⟩
    · left
      rw [List.length_append]
      exact ⟨by omega, hp⟩
    · exact .inr ⟨w, shift _ hw, hk, hp⟩

private theorem VisitFollowing.inChild {E : List Frame.Run.Event} {j : Nat} {i : Nat}
    {v w : Frame.Run.Visit} (h : VisitFollowing E (w.path ++ [i]) j v)
    (hkept : v.kept = true → w.kept = true) (tail : List Frame.Run.Event) :
    VisitFollowing (E ++ .exit w :: tail) w.path j v := by
  have preserve (ev : Frame.Run.Event) (he : E[j + 1]? = some ev) :
      (E ++ .exit w :: tail)[j + 1]? = some ev := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]
    exact he
  refine ⟨fun f cr raw pc s hh => ?_, fun hv hf => ?_⟩
  · obtain ⟨entry, he, hfs, hk, hp⟩ := h.child f cr raw pc s hh
    exact ⟨entry, preserve _ he, hfs, hk, hp⟩
  · right
    rcases h.finish hv hf with ⟨hend, hp⟩ | ⟨caller, hc, hk, hp⟩
    · refine ⟨w, ?_, hkept hv, ?_⟩
      · rw [hend, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
        rfl
      · rw [hp, List.length_append, List.length_singleton]
        omega
    · exact ⟨caller, preserve _ hc, hk, hp⟩

private theorem visitFollowing_head {r out} (t : Frame.Run r (.exit out)) (path : List Nat)
    (kept starts : Bool) (enc : List CallContext) (counter : Nat) (v : Frame.Run.Visit)
    (h : (Frame.Run.eventsFrom t path kept starts enc counter)[0]? = some (.visit v)) :
    VisitFollowing (Frame.Run.eventsFrom t path kept starts enc counter) path 0 v := by
  obtain ⟨tail, he⟩ := eventsFrom_head t path kept starts enc counter
  rw [he, List.getElem?_cons_zero, Option.some.injEq, Frame.Run.Event.visit.injEq] at h
  subst v
  cases t with
  | halt step =>
    constructor
    · intro f cr raw pc s hh
      cases hh
    · intro hk hf
      exact .inl ⟨by rw [Frame.Run.eventsFrom]; rfl, rfl⟩
  | next step rest =>
    constructor
    · intro f cr raw pc s hh
      cases hh
    · intro hk hf
      cases hf
  | callDone step enter resume rest =>
    constructor
    · intro f cr raw pc s hh
      cases hh
    · intro hk hf
      cases hf
  | callRan step enter child resume rest =>
    rename_i f0 p0 pc0 cr0 raw0 state0
    constructor
    · intro f cr raw pc s hh
      simp only [Frame.Run.Node.head, Frame.Run.Head.callRan.injEq] at hh
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hh
      obtain ⟨later, hc⟩ := eventsFrom_head child (path ++ [counter])
        (kept && Frame.settlementCommits f0 raw0) true (r.context :: enc) 0
      let w : Frame.Run.Visit :=
        ⟨⟨cr0, raw0, child⟩, path ++ [counter], kept && Frame.settlementCommits f0 raw0,
          true, r.context :: enc⟩
      refine ⟨w, ?_, rfl, rfl, ?_⟩
      · rw [Frame.Run.eventsFrom, List.getElem?_cons_succ, hc, List.cons_append]
        rfl
      · change path.length < (path ++ [counter]).length
        rw [List.length_append, List.length_singleton]
        omega
    · intro hk hf
      cases hf
  | callDoneEnd step enter resume =>
    constructor
    · intro f cr raw pc s hh
      cases hh
    · intro hk hf
      cases hf
  | callRanEnd step enter child resume =>
    constructor
    · intro f cr raw pc s hh
      cases hh
    · intro hk hf
      cases hf

/-- The typed successor facts at every visit occurrence in a frame's event list. -/
theorem eventsFrom_following {r out} (t : Frame.Run r (.exit out)) :
    ∀ path kept starts enc counter j v,
    (Frame.Run.eventsFrom t path kept starts enc counter)[j]? = some (.visit v) →
    VisitFollowing (Frame.Run.eventsFrom t path kept starts enc counter) path j v := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit) (he : e = .exit out),
      ∀ path kept starts enc counter j v,
      (Frame.Run.eventsFrom (he ▸ t) path kept starts enc counter)[j]? = some (.visit v) →
      VisitFollowing (Frame.Run.eventsFrom (he ▸ t) path kept starts enc counter) path j v
    from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt step =>
    intro out he path kept starts enc counter j v h
    cases he
    cases j with
    | zero => exact visitFollowing_head _ _ _ _ _ _ _ h
    | succ j => rw [Frame.Run.eventsFrom, List.getElem?_cons_succ, List.getElem?_nil] at h; cases h
  | next step rest ih =>
    intro out he path kept starts enc counter j v h
    subst he
    cases j with
    | zero => exact visitFollowing_head _ _ _ _ _ _ _ h
    | succ j =>
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      rw [Frame.Run.eventsFrom]
      simpa only [List.singleton_append, List.length_singleton, Nat.add_comm] using
        (ih out rfl _ _ _ _ _ j v h).prepend [_]
  | callDone step enter resume rest ih =>
    intro out he path kept starts enc counter j v h
    subst he
    cases j with
    | zero => exact visitFollowing_head _ _ _ _ _ _ _ h
    | succ j =>
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      rw [Frame.Run.eventsFrom]
      simpa only [List.singleton_append, List.length_singleton, Nat.add_comm] using
        (ih out rfl _ _ _ _ _ j v h).prepend [_]
  | callRan step enter child resume rest ihc ih =>
    intro out he path kept starts enc counter j v h
    subst he
    cases j with
    | zero => exact visitFollowing_head _ _ _ _ _ _ _ h
    | succ j =>
      rename_i r0 f p0 pc0 cr0 raw state0
      let caller : Frame.Run.Visit := ⟨⟨r0, out, .callRan step enter child resume rest⟩, path, kept, starts, enc⟩
      let middle := Frame.Run.eventsFrom child (path ++ [counter]) (kept && Frame.settlementCommits f raw)
        true (r0.context :: enc) 0
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      by_cases hj : j < middle.length
      · rw [List.getElem?_append_left hj] at h
        have follows := ihc _ rfl _ _ _ _ _ _ _ h
        have keptChild (hv : v.kept = true) : caller.kept = true := by
          exact (Bool.and_eq_true_iff.mp
            (eventsFrom_kept child raw rfl _ _ _ _ _ (.visit v) (List.mem_of_getElem? h) hv)).1
        rw [Frame.Run.eventsFrom]
        simpa only [List.singleton_append, List.length_singleton, Nat.add_comm] using
          ((follows.inChild (w := caller) (i := counter) keptChild _).prepend [.visit caller])
      · rw [List.getElem?_append_right (Nat.le_of_not_gt hj)] at h
        cases hsub : j - middle.length with
        | zero => rw [hsub, List.getElem?_cons_zero] at h; cases h
        | succ k =>
          rw [hsub, List.getElem?_cons_succ] at h
          have follows := ih out rfl _ _ _ _ _ k v h
          have lifted := ((follows.prepend [.exit caller]).prepend middle).prepend [.visit caller]
          simp only [List.singleton_append, List.length_singleton] at lifted
          rw [Frame.Run.eventsFrom, show j + 1 = 1 + (middle.length + (1 + k)) by omega]
          exact lifted
  | callDoneEnd step enter resume =>
    intro out he path kept starts enc counter j v h
    cases he
    cases j with
    | zero => exact visitFollowing_head _ _ _ _ _ _ _ h
    | succ j => rw [Frame.Run.eventsFrom, List.getElem?_cons_succ, List.getElem?_nil] at h; cases h
  | callRanEnd step enter child resume ihc =>
    intro out he path kept starts enc counter j v h
    cases he
    cases j with
    | zero => exact visitFollowing_head _ _ _ _ _ _ _ h
    | succ j =>
      rename_i r0 f0 p0 pc0 cr0 raw0 out0
      let caller : Frame.Run.Visit := ⟨⟨r0, out0, .callRanEnd step enter child resume⟩, path, kept, starts, enc⟩
      let middle := Frame.Run.eventsFrom child (path ++ [counter]) false true (r0.context :: enc) 0
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      by_cases hj : j < middle.length
      · rw [List.getElem?_append_left hj] at h
        have follows := ihc _ rfl _ _ _ _ _ _ _ h
        have keptChild (hv : v.kept = true) : caller.kept = true := by
          have impossible := eventsFrom_kept child raw0 rfl _ _ _ _ _ (.visit v) (List.mem_of_getElem? h) hv
          cases impossible
        rw [Frame.Run.eventsFrom]
        simpa only [List.singleton_append, List.length_singleton, Nat.add_comm] using
          ((follows.inChild (w := caller) (i := counter) keptChild []).prepend [.visit caller])
      · rw [List.getElem?_append_right (Nat.le_of_not_gt hj)] at h
        cases hsub : j - middle.length with
        | zero => rw [hsub, List.getElem?_cons_zero] at h; cases h
        | succ k => rw [hsub, List.getElem?_cons_succ, List.getElem?_nil] at h; cases h

private theorem rootPoint_get {hist : History} {X Y : List Point} {bn k : Nat}
    {root : Root} {pt : Point} (split : hist.points = X ++ rootPoints bn root ++ Y)
    (hit : (rootPoints bn root)[k]? = some pt) :
    hist.points[X.length + k]? = some pt := by
  rw [split, List.append_assoc, Nat.add_comm, getElem?_append_shift,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).1]
  exact hit

private theorem rootEvent_get {hist : History} {X Y : List Point} {bn k : Nat}
    {root : Root} {ev : Frame.Run.Event} (split : hist.points = X ++ rootPoints bn root ++ Y)
    (event : (Frame.Run.events root.run)[k]? = some ev) :
    ∃ outer, hist.points[X.length + k]? =
      some (eventPoint bn (Frame.settlementCommits root.frame root.outcome) outer ev).1 := by
  obtain ⟨o, he⟩ := eventPoints_getElem' bn _ (Frame.Run.events root.run) [] k ev event
  refine ⟨o, rootPoint_get split ?_⟩
  unfold rootPoints
  dsimp only
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp he).1]
  exact he

/-- The place after a call that enters child code is the child's first visit. The resulting
observation is kept when the caller is kept and the child commits. -/
theorem history_child_entry {hist : History} {a : hist.Place} {v : Frame.Run.Visit}
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (hv : (hist.pt a).visit = some v) (head : v.node.head = .callRan f cr raw pc s)
    (hkept : (hist.pt a).kept = true) :
    ∃ (j : hist.Place) (w : Frame.Run.Visit), j.val = a.val + 1 ∧
      (hist.pt j).visit = some w ∧ (hist.pt j).path = some w.path ∧
      v.path.length < w.path.length ∧
      (Frame.settlementCommits f raw = true → hist.Observed j) := by
  obtain ⟨X, Y, bn, root, split, hx, event, hroot⟩ :=
    place_in_root hist a.val (hist.pt a) v (getElem?_pt hist a) hv
  have hf := eventsFrom_following root.run [] true true [] 0 (a.val - X.length) v event
  obtain ⟨w, child, hfs, hk, hp⟩ := hf.child f cr raw pc s head
  obtain ⟨o, atChild⟩ := rootEvent_get split child
  rw [show X.length + (a.val - X.length + 1) = a.val + 1 by omega] at atChild
  have len := (List.getElem?_eq_some_iff.mp atChild).1
  have point := pt_of_getElem? atChild len
  refine ⟨⟨_, len⟩, w, rfl, ?_, ?_, hp, fun commits => ?_⟩
  · rw [point]
    rfl
  · rw [point]
    rfl
  · have both := (point_shape hist a).visitKept v hv
    rw [hkept, hroot] at both
    obtain ⟨hvKept, rootKept⟩ := Bool.and_eq_true_iff.mp both.symm
    refine Or.inr ⟨w, ?_, hfs, ?_, ?_⟩
    · rw [point]
      rfl
    · rw [hk, hvKept, commits]
      rfl
    · rw [point]
      exact rootKept

/-- A kept finishing visit is followed by the root's raw outcome or a return to its
caller. In each case the successor is kept and leaves the finishing visit's frame. -/
theorem history_finish_successor {hist : History} {a : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt a).visit = some v) (hfinish : IsFinishNode v.node = true)
    (hkept : (hist.pt a).kept = true) :
    ∃ j : hist.Place, j.val = a.val + 1 ∧ (hist.pt j).kept = true ∧
      ((hist.pt j).frame = none ∨
        ((hist.pt j).closes = true ∧ ∃ path, (hist.pt j).path = some path ∧ path.length < v.path.length)) := by
  obtain ⟨X, Y, bn, root, split, hx, event, hroot⟩ :=
    place_in_root hist a.val (hist.pt a) v (getElem?_pt hist a) hv
  have both := (point_shape hist a).visitKept v hv
  rw [hkept, hroot] at both
  obtain ⟨hvKept, rootKept⟩ := Bool.and_eq_true_iff.mp both.symm
  have hf := eventsFrom_following root.run [] true true [] 0 (a.val - X.length) v event
  rcases hf.finish hvKept hfinish with ⟨endIndex, _⟩ | ⟨caller, nextEvent, callerKept, shorter⟩
  · set c := Frame.settlementCommits root.frame root.outcome
    let pt : Point :=
      { world := (exitWorld? root.outcome).getD root.running.state.world, block := bn, kept := c,
        deleting := ((exitState? root.outcome).map selfDestructsOf).getD [] }
    have atRaw : (rootPoints bn root)[a.val - X.length + 1]? = some pt := by
      unfold rootPoints
      dsimp only
      have len := eventPoints_length bn c [] (Frame.Run.events root.run)
      change a.val - X.length + 1 = (Frame.Run.events root.run).length at endIndex
      rw [endIndex, ← len, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      rfl
    have atSucc := rootPoint_get split atRaw
    rw [show X.length + (a.val - X.length + 1) = a.val + 1 by omega] at atSucc
    have bounded := (List.getElem?_eq_some_iff.mp atSucc).1
    have next := pt_of_getElem? atSucc bounded
    refine ⟨⟨_, bounded⟩, rfl, ?_, Or.inl ?_⟩
    · rw [next]
      exact rootKept
    · rw [next]
  · obtain ⟨o, next⟩ := rootEvent_get split nextEvent
    rw [show X.length + (a.val - X.length + 1) = a.val + 1 by omega] at next
    have bounded := (List.getElem?_eq_some_iff.mp next).1
    have hpt := pt_of_getElem? next bounded
    have hshape := eventsFrom_exit_head root.run [] true true [] 0 caller (List.mem_of_getElem? nextEvent)
    have hc : ((eventPoint bn (Frame.settlementCommits root.frame root.outcome) o (.exit caller)).1).kept = true ∧
        ((eventPoint bn (Frame.settlementCommits root.frame root.outcome) o (.exit caller)).1).closes = true := by
      rcases hshape with ⟨f, r, raw, pc, s, hs⟩ | ⟨f, r, raw, out, hs⟩ <;>
        simp only [eventPoint, hs, callerKept, rootKept, Bool.true_and, and_self]
    refine ⟨⟨_, bounded⟩, rfl, hpt ▸ hc.1, Or.inr ⟨hpt ▸ hc.2, caller.path, ?_, shorter⟩⟩
    rw [hpt, eventPoint_path]
    rfl

/-- Every kept visit of a committing root belongs to a raw-successful frame. -/
theorem eventsFrom_kept_visit_finishes {r out} (t : Frame.Run r (.exit out)) :
    ∀ path kept starts enc counter v, (kept = true → Frame.rawFinished out = true) →
      Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept starts enc counter →
      v.kept = true → Frame.rawFinished v.node.exit = true := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit) (he : e = .exit out),
      ∀ path kept starts enc counter v, (kept = true → Frame.rawFinished out = true) →
        Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom (he ▸ t) path kept starts enc counter →
        v.kept = true → Frame.rawFinished v.node.exit = true
    from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt step =>
    intro out he path kept starts enc counter v hroot hmem hv
    cases he
    rw [Frame.Run.eventsFrom] at hmem
    obtain eq := Frame.Run.Event.visit.inj (List.mem_singleton.mp hmem)
    subst v
    exact hroot hv
  | next step rest ih =>
    intro out he path kept starts enc counter v hroot hmem hv
    subst he
    rw [Frame.Run.eventsFrom] at hmem
    rcases List.mem_cons.mp hmem with eq | tail
    · have eq := Frame.Run.Event.visit.inj eq
      subst v
      exact hroot hv
    · exact ih out rfl _ _ _ _ _ v hroot tail hv
  | callDone step enter resume rest ih =>
    intro out he path kept starts enc counter v hroot hmem hv
    subst he
    rw [Frame.Run.eventsFrom] at hmem
    rcases List.mem_cons.mp hmem with eq | tail
    · have eq := Frame.Run.Event.visit.inj eq
      subst v
      exact hroot hv
    · exact ih out rfl _ _ _ _ _ v hroot tail hv
  | callRan step enter child resume rest ihc ih =>
    intro out he path kept starts enc counter v hroot hmem hv
    subst he
    rw [Frame.Run.eventsFrom] at hmem
    rcases List.mem_cons.mp hmem with eq | tail
    · have eq := Frame.Run.Event.visit.inj eq
      subst v
      exact hroot hv
    · rcases List.mem_append.mp tail with within | after
      · exact ihc _ rfl _ _ _ _ _ v
          (fun hk => Frame.raw_commits_of_settlementCommits (Bool.and_eq_true_iff.mp hk).2) within hv
      · rcases List.mem_cons.mp after with eq | later
        · cases eq
        · exact ih out rfl _ _ _ _ _ v hroot later hv
  | callDoneEnd step enter resume =>
    intro out he path kept starts enc counter v hroot hmem hv
    cases he
    rw [Frame.Run.eventsFrom] at hmem
    obtain eq := Frame.Run.Event.visit.inj (List.mem_singleton.mp hmem)
    subst v
    exact hroot hv
  | callRanEnd step enter child resume ihc =>
    intro out he path kept starts enc counter v hroot hmem hv
    cases he
    rw [Frame.Run.eventsFrom] at hmem
    rcases List.mem_cons.mp hmem with eq | tail
    · have eq := Frame.Run.Event.visit.inj eq
      subst v
      exact hroot hv
    · rcases List.mem_append.mp tail with within | after
      · exact ihc _ rfl (path ++ [counter]) false true _ 0 v (fun h => nomatch h) within hv
      · cases List.mem_singleton.mp after

/-- The frame of a kept history visit finishes successfully. -/
theorem history_kept_visit_finishes {hist : History} {a : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt a).visit = some v) (hkept : (hist.pt a).kept = true) :
    Frame.rawFinished v.node.exit = true := by
  obtain ⟨_, _, _, root, _, _, atRoot, hroot⟩ :=
    place_in_root hist a.val (hist.pt a) v (getElem?_pt hist a) hv
  have both := (point_shape hist a).visitKept v hv
  rw [hkept, hroot] at both
  obtain ⟨visitKept, rootKept⟩ := Bool.and_eq_true_iff.mp both.symm
  exact eventsFrom_kept_visit_finishes root.run [] true true [] 0 v
    (fun _ => Frame.raw_commits_of_settlementCommits rootKept) (List.mem_of_getElem? atRoot) visitKept

private theorem spine_two_of_ran {n : Frame.Run.Node} (h : IsRanCall n = true) :
    2 ≤ (Frame.Run.spine n.run).length := by
  rcases n with ⟨r, out, run⟩
  cases run with
  | callRan step enter child resume rest =>
    have nonempty := (List.getElem?_eq_some_iff.mp (spine_zero rest)).1
    rw [Frame.Run.spine, List.length_cons]
    omega
  | halt | next | callDone | callDoneEnd | callRanEnd => cases h

/-- The return belonging to the child opened at a given call visit. Every intervening place
lies on a strictly deeper frame path. -/
theorem history_ran_return_paths {hist : History} {a : hist.Place} {v : Frame.Run.Visit}
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (hv : (hist.pt a).visit = some v) (head : v.node.head = .callRan f cr raw pc s)
    (hkept : (hist.pt a).kept = true) :
    ∃ b : hist.Place, a < b ∧ (hist.pt b).closes = true ∧ (hist.pt b).visit = none ∧
      (hist.pt b).kept = true ∧ (hist.pt b).restored = !Frame.settlementCommits f raw ∧
      (hist.pt b).path = some v.path ∧
      (∀ n, v.node.parentNext = some n → (hist.pt b).world = n.start.state.world) ∧
      ∀ j : hist.Place, a < j → j < b →
        ∃ path, (hist.pt j).path = some path ∧ v.path.length < path.length ∧ v.path <+: path := by
  obtain ⟨entryAt, entry, d, hloc, he, hs, i, hn, hd, vEq⟩ := visit_on_spine hist a v hv
  let sp := Frame.Run.spine entry.node.run
  let P := spinePos entry.node.run
  have ran : IsRanCall v.node = true := by unfold IsRanCall; rw [head]
  have hnext : i + 1 < sp.length := by
    change i + 1 < (Frame.Run.spine entry.node.run).length
    have h := spine_two_of_ran ran
    have hlen := spine_drop_length entry.node.run hn
    omega
  let next := sp[i + 1]
  have hn' : sp[i + 1]? = some next := List.getElem?_eq_getElem hnext
  obtain ⟨len, placed, following⟩ := spine_bridge hist entryAt.val (hist.pt entryAt) entry
    (getElem?_pt hist entryAt) he hs
  have posNext : i + 1 < P.length := by change i + 1 < (spinePos entry.node.run).length; rw [len]; exact hnext
  let d' := P[i + 1]
  have hd' : P[i + 1]? = some d' := List.getElem?_eq_getElem posNext
  obtain ⟨pt, atA, _, _, _, _, sameKept, _, _, _⟩ := placed i v.node d hn hd
  rw [hloc, getElem?_pt hist a, Option.some.injEq] at atA
  have heKept : (hist.pt entryAt).kept = true := sameKept.symm.trans (atA ▸ hkept)
  have hp : v.path = entry.path := by
    have h := congrArg Frame.Run.Visit.path vEq
    exact h
  obtain ⟨spaced, ⟨ret, atRet, hclose, hnoVisit, hretWorld, _, hretPath, hretKept, _, effect⟩, inside⟩ :=
    (following i v.node next d d' hn hn' hd hd').2 ran
  have bound := (List.getElem?_eq_some_iff.mp atRet).1
  have retPoint := pt_of_getElem? atRet bound
  have pathAtRet : ret.path = some v.path := by rw [hp]; exact hretPath
  refine ⟨⟨_, bound⟩, ?_, retPoint ▸ hclose, retPoint ▸ hnoVisit, retPoint ▸ hretKept.trans heKept,
    retPoint ▸ (effect f cr raw pc s head).1, retPoint ▸ pathAtRet, ?_, fun j h1 h2 => ?_⟩
  · change a.val < entryAt.val + d' - 1
    omega
  · intro n hnextNode
    have eq := Frame.Run.Node.parentNext_unique (spine_next entry.node.run i v.node next hn hn') hnextNode
    exact retPoint ▸ (eq ▸ hretWorld)
  · have hj1 : entryAt.val + d < j.val := by rw [hloc]; exact h1
    have hj2 : j.val + 1 < entryAt.val + d' := by
      change j.val < entryAt.val + d' - 1 at h2
      omega
    obtain ⟨atJ, path, atPlace, pathAt, deeper, hprefix⟩ := inside j.val hj1 hj2
    rw [getElem?_pt hist j, Option.some.injEq] at atPlace
    exact ⟨path, atPlace ▸ pathAt, hp ▸ deeper, hp ▸ hprefix⟩

/-- The matching return and the strict path depth of its intervening places. -/
theorem history_ran_return {hist : History} {a : hist.Place} {v : Frame.Run.Visit}
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (hv : (hist.pt a).visit = some v) (head : v.node.head = .callRan f cr raw pc s)
    (hkept : (hist.pt a).kept = true) :
    ∃ b : hist.Place, a < b ∧ (hist.pt b).closes = true ∧ (hist.pt b).visit = none ∧
      (hist.pt b).kept = true ∧ (hist.pt b).restored = !Frame.settlementCommits f raw ∧
      ∀ j : hist.Place, a < j → j < b →
        ∃ path, (hist.pt j).path = some path ∧ v.path.length < path.length := by
  obtain ⟨b, later, closes, visit, kept, restored, _, _, between⟩ := history_ran_return_paths hv head hkept
  refine ⟨b, later, closes, visit, kept, restored, fun j hj hret => ?_⟩
  obtain ⟨path, atPath, deeper, _⟩ := between j hj hret
  exact ⟨path, atPath, deeper⟩

end Blanc.Chain
