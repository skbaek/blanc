import Blanc.Chain.SegmentPlaces
import Blanc.Chain.PointPairs

/-!
# Recovering the spine occurrence of a history visit

A visit is located by its index in the root events, including the events of
children and the returns that separate a caller's spine nodes. Equal visits at
different places need not be identified.
-/

namespace Blanc.Chain

open Jaune

/-- The occurrence of a frame's own spine visit at its offset in that frame's events. -/
def OwnSpineVisit {r out} (t : Frame.Run r (.exit out)) (path : List Nat)
    (kept starts : Bool) (enclosing : List CallContext) (offset : Nat) (v : Frame.Run.Visit) : Prop :=
  ∃ i, (Frame.Run.spine t)[i]? = some v.node ∧ (spinePos t)[i]? = some offset ∧
    v = spineVisit v.node path kept starts enclosing i

/-- A visit occurrence and the actual entry occurrence of its frame in the same event list. -/
def LocatedSpineVisit (events : List Frame.Run.Event) (j : Nat) (v : Frame.Run.Visit) : Prop :=
  ∃ q entry offset, q + offset = j ∧ events[q]? = some (.visit entry) ∧ entry.frameStart = true ∧
    OwnSpineVisit entry.node.run entry.path entry.kept true entry.enclosing offset v

private theorem LocatedSpineVisit.appendLeft {events tail : List Frame.Run.Event} {j : Nat}
    {v : Frame.Run.Visit} (h : LocatedSpineVisit events j v) (hj : j < events.length) :
    LocatedSpineVisit (events ++ tail) j v := by
  obtain ⟨q, entry, offset, hsum, he, hs, hv⟩ := h
  exact ⟨q, entry, offset, hsum, by rw [List.getElem?_append_left (by omega)]; exact he, hs, hv⟩

private theorem LocatedSpineVisit.prepend {events : List Frame.Run.Event} {j : Nat}
    {v : Frame.Run.Visit} (h : LocatedSpineVisit events j v) (pre : List Frame.Run.Event) :
    LocatedSpineVisit (pre ++ events) (pre.length + j) v := by
  obtain ⟨q, entry, offset, hsum, he, hs, hv⟩ := h
  refine ⟨pre.length + q, entry, offset, by omega, ?_, hs, hv⟩
  rw [Nat.add_comm, getElem?_append_shift]
  exact he

private theorem ownSpineVisit_at_entry {r out} (t : Frame.Run r (.exit out)) (path : List Nat)
    (kept : Bool) (enc : List CallContext) {j : Nat} {v : Frame.Run.Visit}
    (h : OwnSpineVisit t path kept true enc j v) :
    LocatedSpineVisit (Frame.Run.eventsFrom t path kept true enc 0) j v := by
  obtain ⟨rest, he⟩ := eventsFrom_head t path kept true enc 0
  exact ⟨0, ⟨⟨r, out, t⟩, path, kept, true, enc⟩, j, Nat.zero_add _,
    by rw [he]; rfl, rfl, h⟩

private theorem ownSpineVisit_cons {r out r' out'} {t : Frame.Run r (.exit out)}
    {rest : Frame.Run r' (.exit out')} {path : List Nat} {kept starts : Bool}
    {enc : List CallContext} {j shift : Nat} {v : Frame.Run.Visit}
    (hsp : Frame.Run.spine t = ⟨r, out, t⟩ :: Frame.Run.spine rest)
    (hpos : spinePos t = 0 :: (spinePos rest).map (· + shift))
    (h : OwnSpineVisit rest path kept false enc j v) :
    OwnSpineVisit t path kept starts enc (j + shift) v := by
  obtain ⟨i, hn, hd, hv⟩ := h
  refine ⟨i + 1, ?_, ?_, hv.trans (spineVisit_succ _ _ _ _ _ _).symm⟩
  · rw [hsp, List.getElem?_cons_succ]
    exact hn
  · rw [hpos, List.getElem?_cons_succ, List.getElem?_map, hd]
    rfl

private theorem ownSpineVisit_head {r out} (t : Frame.Run r (.exit out)) (path : List Nat)
    (kept starts : Bool) (enc : List CallContext) (counter : Nat) (v : Frame.Run.Visit)
    (h : (Frame.Run.eventsFrom t path kept starts enc counter)[0]? = some (.visit v)) :
    OwnSpineVisit t path kept starts enc 0 v := by
  obtain ⟨rest, he⟩ := eventsFrom_head t path kept starts enc counter
  rw [he, List.getElem?_cons_zero, Option.some.injEq, Frame.Run.Event.visit.injEq] at h
  subst v
  exact ⟨0, spine_zero t, spinePos_zero t, rfl⟩

/-- Inverting an indexed visit gives a spine occurrence of the current run or a located frame
entry inside that run. The current run can start in the middle of a frame. -/
theorem eventsFrom_visit_spine {r out} (t : Frame.Run r (.exit out)) :
    ∀ (path : List Nat) (kept starts : Bool) (enc : List CallContext) (counter j : Nat)
      (v : Frame.Run.Visit),
      (Frame.Run.eventsFrom t path kept starts enc counter)[j]? = some (.visit v) →
      OwnSpineVisit t path kept starts enc j v ∨
        LocatedSpineVisit (Frame.Run.eventsFrom t path kept starts enc counter) j v := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit) (he : e = .exit out),
      ∀ (path : List Nat) (kept starts : Bool) (enc : List CallContext) (counter j : Nat)
        (v : Frame.Run.Visit),
        (Frame.Run.eventsFrom (he ▸ t) path kept starts enc counter)[j]? = some (.visit v) →
        OwnSpineVisit (he ▸ t) path kept starts enc j v ∨
          LocatedSpineVisit (Frame.Run.eventsFrom (he ▸ t) path kept starts enc counter) j v
    from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he path kept starts enc counter j v h
    cases he
    cases j with
    | zero => exact .inl (ownSpineVisit_head _ _ _ _ _ _ _ h)
    | succ j => rw [Frame.Run.eventsFrom, List.getElem?_cons_succ, List.getElem?_nil] at h; cases h
  | next hs rest ih =>
    intro out he path kept starts enc counter j v h
    subst he
    cases j with
    | zero => exact .inl (ownSpineVisit_head _ _ _ _ _ _ _ h)
    | succ j =>
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      rcases ih _ rfl _ _ _ _ _ _ _ h with own | located
      · exact .inl (ownSpineVisit_cons (by rw [Frame.Run.spine]) (by rw [spinePos]) own)
      · rw [Frame.Run.eventsFrom]
        right
        simpa only [List.singleton_append, List.length_singleton, Nat.add_comm] using (located.prepend [_])
  | callDone hs enter resume rest ih =>
    intro out he path kept starts enc counter j v h
    subst he
    cases j with
    | zero => exact .inl (ownSpineVisit_head _ _ _ _ _ _ _ h)
    | succ j =>
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      rcases ih _ rfl _ _ _ _ _ _ _ h with own | located
      · exact .inl (ownSpineVisit_cons (by rw [Frame.Run.spine]) (by rw [spinePos]) own)
      · rw [Frame.Run.eventsFrom]
        right
        simpa only [List.singleton_append, List.length_singleton, Nat.add_comm] using (located.prepend [_])
  | callRan hs enter child resume rest ihc ih =>
    intro out he path kept starts enc counter j v h
    subst he
    cases j with
    | zero => exact .inl (ownSpineVisit_head _ _ _ _ _ _ _ h)
    | succ j =>
      rename_i r0 f p0 pc0 cr0 raw state0
      let middle := Frame.Run.eventsFrom child (path ++ [counter]) (kept && Frame.settlementCommits f raw)
        true (r0.context :: enc) 0
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      by_cases hj : j < middle.length
      · rw [List.getElem?_append_left hj] at h
        have loc : LocatedSpineVisit middle j v :=
          (ihc _ rfl _ _ _ _ _ _ _ h).elim (ownSpineVisit_at_entry child _ _ _) id
        rw [Frame.Run.eventsFrom]
        right
        simpa only [List.singleton_append, List.length_singleton, Nat.add_comm] using
          ((loc.appendLeft hj).prepend [_])
      · rw [List.getElem?_append_right (Nat.le_of_not_gt hj)] at h
        cases hsub : j - middle.length with
        | zero => rw [hsub, List.getElem?_cons_zero] at h; cases h
        | succ k =>
          rw [hsub, List.getElem?_cons_succ] at h
          have hlen : middle.length = evLen child := eventsFrom_length child _ _ _ _ _
          have hj' : j + 1 = k + (evLen child + 2) := by omega
          rcases ih _ rfl _ _ _ _ _ _ _ h with own | loc
          · rw [hj']
            exact .inl (ownSpineVisit_cons (by rw [Frame.Run.spine]) (by rw [spinePos]) own)
          · rw [Frame.Run.eventsFrom]
            right
            let caller : Frame.Run.Visit := ⟨⟨r0, out, .callRan hs enter child resume rest⟩,
              path, kept, starts, enc⟩
            have lifted := ((loc.prepend [.exit caller]).prepend middle).prepend [.visit caller]
            simp only [List.singleton_append, List.length_singleton] at lifted
            rw [show j + 1 = 1 + (middle.length + (1 + k)) by omega]
            exact lifted
  | callDoneEnd hs enter resume =>
    intro out he path kept starts enc counter j v h
    cases he
    cases j with
    | zero => exact .inl (ownSpineVisit_head _ _ _ _ _ _ _ h)
    | succ j => rw [Frame.Run.eventsFrom, List.getElem?_cons_succ, List.getElem?_nil] at h; cases h
  | callRanEnd hs enter child resume ihc =>
    intro out he path kept starts enc counter j v h
    cases he
    cases j with
    | zero => exact .inl (ownSpineVisit_head _ _ _ _ _ _ _ h)
    | succ j =>
      rename_i r0 f0 p0 pc0 cr0 raw0 out0
      let middle := Frame.Run.eventsFrom child (path ++ [counter]) false true (r0.context :: enc) 0
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      by_cases hj : j < middle.length
      · rw [List.getElem?_append_left hj] at h
        have loc : LocatedSpineVisit middle j v :=
          (ihc _ rfl _ _ _ _ _ _ _ h).elim (ownSpineVisit_at_entry child _ _ _) id
        rw [Frame.Run.eventsFrom]
        right
        simpa only [List.singleton_append, List.length_singleton, Nat.add_comm] using
          ((loc.appendLeft hj).prepend [_])
      · rw [List.getElem?_append_right (Nat.le_of_not_gt hj)] at h
        cases hsub : j - middle.length with
        | zero => rw [hsub, List.getElem?_cons_zero] at h; cases h
        | succ k => rw [hsub, List.getElem?_cons_succ, List.getElem?_nil] at h; cases h

/-- Every visit at a history place has a preceding entry and an indexed occurrence on
that entry's spine. -/
theorem visit_on_spine (hist : History) (j : hist.Place) (v : Frame.Run.Visit)
    (hv : (hist.pt j).visit = some v) :
    ∃ (entryAt : hist.Place) (entry : Frame.Run.Visit) (offset : Nat), entryAt.val + offset = j.val ∧
      (hist.pt entryAt).visit = some entry ∧ entry.frameStart = true ∧
      OwnSpineVisit entry.node.run entry.path entry.kept true entry.enclosing offset v := by
  obtain ⟨X, Y, bn, root, split, hX, visit, _⟩ :=
    place_in_root hist j.val (hist.pt j) v (getElem?_pt hist j) hv
  have located : LocatedSpineVisit (Frame.Run.events root.run) (j.val - X.length) v :=
    (eventsFrom_visit_spine root.run [] true true [] 0 _ v visit).elim
      (ownSpineVisit_at_entry root.run [] true []) id
  obtain ⟨q, entry, off, hsum, atEntry, hs, own⟩ := located
  obtain ⟨outer, hpt⟩ := eventPoints_getElem' bn (Frame.settlementCommits root.frame root.outcome)
    (Frame.Run.events root.run) [] q _ atEntry
  have entryPt : hist.points[X.length + q]? =
      some (eventPoint bn (Frame.settlementCommits root.frame root.outcome) outer (.visit entry)).1 := by
    rw [split, List.append_assoc, Nat.add_comm, getElem?_append_shift]
    unfold rootPoints
    dsimp only
    rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hpt).1]
    exact hpt
  have bound := (List.getElem?_eq_some_iff.mp entryPt).1
  exact ⟨⟨_, bound⟩, entry, off, by change X.length + q + off = j.val; omega, by rw [pt_of_getElem? entryPt bound]; rfl, hs, own⟩

/-- A place that carries a visit is not a block tip. -/
theorem visit_not_tip {hist : History} {j : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some v) : (hist.pt j).tip = false := by
  obtain ⟨X, Y, bn, root, split, hX, visit, _⟩ :=
    place_in_root hist j.val (hist.pt j) v (getElem?_pt hist j) hv
  set q := j.val - X.length
  obtain ⟨outer, hpt⟩ := eventPoints_getElem' bn (Frame.settlementCommits root.frame root.outcome)
    (Frame.Run.events root.run) [] q _ visit
  have entryPt : hist.points[j.val]? =
      some (eventPoint bn (Frame.settlementCommits root.frame root.outcome) outer (.visit v)).1 := by
    rw [show j.val = q + X.length by omega, split, List.append_assoc, getElem?_append_shift]
    unfold rootPoints
    dsimp only
    rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp hpt).1]
    exact hpt
  rw [getElem?_pt hist j, Option.some.injEq] at entryPt
  rw [entryPt]
  rfl

/-- A visit after the entry on the same frame's spine is neither a tip nor a frame entry. -/
theorem not_observed_of_nonentry {hist : History} {j : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some v) (hs : v.frameStart = false) : ¬ hist.Observed j := by
  rintro (tip | ⟨other, ho, starts, _, _⟩)
  · rw [visit_not_tip hv] at tip
    cases tip
  · have eq := Option.some.inj (ho.symm.trans hv)
    subst other
    rw [hs] at starts
    cases starts

/-- A return boundary of a call cannot be one of the frozen fee observations. -/
theorem not_observed_of_closes {hist : History} {j : hist.Place}
    (hc : (hist.pt j).closes = true) : ¬ hist.Observed j := by
  obtain ⟨tip, none⟩ := exit_point_shape hist j.val (hist.pt j) (getElem?_pt hist j) hc
  rintro (ht | ⟨v, hv, _, _, _⟩)
  · rw [tip] at ht
    cases ht
  · rw [none] at hv
    cases hv

end Blanc.Chain
