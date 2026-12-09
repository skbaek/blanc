import Blanc.Uniswap.V4.Proof.SegmentLocks

/-! The event immediately before a nested frame's entry is its own caller. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

private def EntryCaller (pre : List Frame.Run.Event) (entry : Frame.Run.Visit) : Prop :=
  ∃ (before : List Frame.Run.Event) (site : Frame.Run.Visit) (sp : Spawn),
    pre = before ++ [.visit site] ∧ spawnOf site = some sp ∧ sp.atEntry = false ∧
      enter sp.child = .run entry.node.start ∧ entry.enclosing = site.node.start.context :: site.enclosing

private theorem EntryCaller.prepend {pre : List Frame.Run.Event} {entry : Frame.Run.Visit}
    (h : EntryCaller pre entry) (A : List Frame.Run.Event) : EntryCaller (A ++ pre) entry := by
  obtain ⟨before, site, sp, rfl, hs, ha, he, henc⟩ := h
  exact ⟨A ++ before, site, sp, (List.append_assoc _ _ _).symm, hs, ha, he, henc⟩

/-- Inverting a frame-start event identifies the preceding spawn in the same root, if any. -/
private theorem events_entry_caller : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (out : Except Fault Frame.Exit) (he : e = .exit out) (path : List Nat) (kept starts : Bool)
    (enc : List CallContext) (counter : Nat) (pre post : List Frame.Run.Event) (entry : Frame.Run.Visit),
    Frame.Run.eventsFrom (he ▸ t) path kept starts enc counter = pre ++ .visit entry :: post →
    entry.frameStart = true →
    (pre = [] ∧ entry = ⟨⟨r, out, he ▸ t⟩, path, kept, starts, enc⟩) ∨ EntryCaller pre entry := by
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he path kept starts enc counter pre post entry h hentry
    cases he
    rw [Frame.Run.eventsFrom] at h
    rcases split_cons h.symm with ⟨rfl, h, _⟩ | ⟨pre', rfl, impossible⟩
    · exact .inl ⟨rfl, Frame.Run.Event.visit.inj h⟩
    · cases pre' <;> cases impossible
  | next hs rest ih =>
    intro out he path kept starts enc counter pre post entry h hentry
    subst he
    rw [Frame.Run.eventsFrom] at h
    rcases split_cons h.symm with ⟨rfl, h, _⟩ | ⟨pre', rfl, htail⟩
    · exact .inl ⟨rfl, Frame.Run.Event.visit.inj h⟩
    · rcases ih out rfl path kept false enc counter pre' post entry htail.symm hentry with head | later
      · rw [head.2] at hentry
        cases hentry
      · exact .inr (later.prepend [_])
  | callDone hs he' hr rest ih =>
    intro out he path kept starts enc counter pre post entry h hentry
    subst he
    rw [Frame.Run.eventsFrom] at h
    rcases split_cons h.symm with ⟨rfl, h, _⟩ | ⟨pre', rfl, htail⟩
    · exact .inl ⟨rfl, Frame.Run.Event.visit.inj h⟩
    · rcases ih out rfl path kept false enc (counter + 1) pre' post entry htail.symm hentry with head | later
      · rw [head.2] at hentry
        cases hentry
      · exact .inr (later.prepend [_])
  | @callRan r f pending pc cr raw state e hs enterChild child resume rest ihc ihr =>
    intro out he path kept starts enc counter pre post entry h hentry
    subst he
    rw [Frame.Run.eventsFrom] at h
    rcases split_cons h.symm with ⟨rfl, h, _⟩ | ⟨pre', rfl, htail⟩
    · exact .inl ⟨rfl, Frame.Run.Event.visit.inj h⟩
    · rcases split_append htail with ⟨post', hchild, _⟩ | ⟨after, rfl, hafter⟩
      · rcases ihc raw rfl _ _ true _ 0 pre' post' entry hchild hentry with ⟨rfl, rfl⟩ | nested
        · exact .inr ⟨[], _, _, rfl, rfl, rfl, enterChild, rfl⟩
        · exact .inr (nested.prepend [_])
      · rcases split_cons hafter.symm with ⟨_, bad, _⟩ | ⟨pre'', rfl, hrest⟩
        · cases bad
        · rcases ihr out rfl path kept false enc (counter + 1) pre'' post entry hrest.symm hentry with head | later
          · rw [head.2] at hentry
            cases hentry
          · exact .inr ((later.prepend [_]).prepend _ |>.prepend [_])
  | callDoneEnd hs he' hr =>
    intro out he path kept starts enc counter pre post entry h hentry
    cases he
    rw [Frame.Run.eventsFrom] at h
    rcases split_cons h.symm with ⟨rfl, h, _⟩ | ⟨pre', rfl, impossible⟩
    · exact .inl ⟨rfl, Frame.Run.Event.visit.inj h⟩
    · cases pre' <;> cases impossible
  | @callRanEnd r f pending pc cr raw exit hs enterChild child resume ihc =>
    intro out he path kept starts enc counter pre post entry h hentry
    cases he
    rw [Frame.Run.eventsFrom] at h
    rcases split_cons h.symm with ⟨rfl, h, _⟩ | ⟨pre', rfl, htail⟩
    · exact .inl ⟨rfl, Frame.Run.Event.visit.inj h⟩
    · rcases split_append htail with ⟨post', hchild, _⟩ | ⟨after, rfl, hafter⟩
      · rcases ihc raw rfl _ _ true _ 0 pre' post' entry hchild hentry with ⟨rfl, rfl⟩ | nested
        · exact .inr ⟨[], _, _, rfl, rfl, rfl, enterChild, rfl⟩
        · exact .inr (nested.prepend [_])
      · rcases split_cons hafter.symm with ⟨_, bad, _⟩ | ⟨xs, _, hnil⟩
        · cases bad
        · cases xs <;> cases hnil

/-- A frame entry either belongs to the root or immediately follows the visit that spawned it. -/
theorem frame_entry_site {hist : History} {q : hist.Place} {entry : Frame.Run.Visit}
    (hv : (hist.pt q).visit = some entry) (hentry : entry.frameStart = true) :
    entry.enclosing = [] ∨ ∃ (j : hist.Place) (w : Frame.Run.Visit) (sp : Spawn),
      q.val = j.val + 1 ∧ (hist.pt j).visit = some w ∧ spawnOf w = some sp ∧ sp.atEntry = false ∧
      enter sp.child = .run entry.node.start ∧ entry.enclosing = w.node.start.context :: w.enclosing := by
  obtain ⟨X, Y, bn, root, points, hX, he, _⟩ := place_in_root hist q.val (hist.pt q) entry
    (getElem?_pt hist q) hv
  let E := Frame.Run.events root.run
  let i := q.val - X.length
  have hi : i < E.length := (List.getElem?_eq_some_iff.mp he).1
  have hread : E[i] = Frame.Run.Event.visit entry := (List.getElem?_eq_some_iff.mp he).2
  have hsplit : E = E.take i ++ Frame.Run.Event.visit entry :: E.drop (i + 1) := by
    rw [← hread, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  rcases events_entry_caller root.run root.outcome rfl [] true true [] 0 (E.take i) _ entry hsplit hentry with
    ⟨_, rfl⟩ | ⟨before, site, sp, hbefore, hsp, ha, hr, enc⟩
  · exact .inl rfl
  have len := congrArg List.length hbefore
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi), List.length_append, List.length_singleton] at len
  have hj : X.length + before.length < hist.points.length := by
    have hlt := q.isLt
    dsimp only [i] at len
    omega
  let j : hist.Place := ⟨X.length + before.length, hj⟩
  have atSite : E[before.length]? = some (.visit site) := by
    rw [hsplit, hbefore, List.append_assoc, List.singleton_append,
      List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  obtain ⟨o, atPt⟩ := eventPoints_getElem' bn (Frame.settlementCommits root.frame root.outcome) E []
    before.length (.visit site) atSite
  have atPoint : hist.points[j.val]? = some (eventPoint bn (Frame.settlementCommits root.frame root.outcome) o (.visit site)).1 := by
    change hist.points[X.length + before.length]? = _
    rw [points, List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    unfold rootPoints
    dsimp only
    rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp atPt).1]
    exact atPt
  refine .inr ⟨j, site, sp, ?_, ?_, hsp, ha, hr, enc⟩
  · dsimp only [j, i] at len ⊢
    omega
  · have hp : hist.pt j = _ := pt_of_getElem? atPoint _
    rw [hp]
    rfl

/-- A genuine frame entry with no enclosing frames is the top-level root's running frame. -/
theorem root_entry_running {root : TopLevel.Execution} {entry : Frame.Run.Visit} (hv : entry ∈ root.run.visits)
    (hs : entry.frameStart = true) (he : entry.enclosing = []) : entry.node.start = root.running := by
  obtain ⟨ev, hm, hv⟩ := List.mem_filterMap.mp hv
  cases ev with
  | exit v => cases hv
  | visit v =>
    have eq : v = entry := Option.some.inj hv
    subst v
    obtain ⟨pre, post, hp⟩ := List.append_of_mem hm
    rcases events_entry_caller root.run root.outcome rfl [] true true [] 0 pre post entry hp hs with
      ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, henc⟩
    · rfl
    · rw [he] at henc
      cases henc

end Blanc.V4.Proof
