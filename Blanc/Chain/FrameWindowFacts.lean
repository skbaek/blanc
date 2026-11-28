import Blanc.Chain.ScanUndoPlaces

/-! The indexed history window of an entered frame is exactly its own event suffix. -/

namespace Blanc.Chain

open Jaune

private theorem frameWindow_split {pts pre inside tail : List Point} {stop : Point}
    {j : Nat} {path : List Nat}
    (hs : pts = pre ++ inside ++ stop :: tail) (hj : pre.length = j + 1)
    (hi : ∀ pt ∈ inside, ∃ p, pt.path = some p ∧ path <+: p)
    (hstop : ∀ p, stop.path = some p → ¬ path <+: p) :
    frameWindow pts j path = inside.zipIdx (j + 1) := by
  have hs' : pts = pre ++ (inside ++ stop :: tail) := by rw [hs, List.append_assoc]
  unfold frameWindow
  rw [hs', List.zipIdx_append, List.drop_left' (by rw [List.length_zipIdx, hj]), Nat.zero_add,
    hj, List.zipIdx_append]
  rw [List.takeWhile_append_of_pos]
  · rw [List.zipIdx_cons, List.takeWhile_cons_of_neg, List.append_nil]
    intro h
    cases hp : stop.path with
    | none => simp only [hp, Bool.false_eq_true] at h
    | some p => exact hstop p hp (List.isPrefixOf_iff_prefix.mp (by simpa only [hp] using h))
  · intro pair hm
    obtain ⟨p, hp, hprefix⟩ := hi pair.1 (List.fst_mem_of_mem_zipIdx hm)
    simp only [hp, List.isPrefixOf_iff_prefix]
    exact hprefix

/-- The frozen window contains exactly the points of the entered occurrence after its first visit.
Its end is either the caller's shorter path or a point outside the root run. -/
theorem frameWindow_at_entry {hist : History} {j : Nat} {pt : Point} {v : Frame.Run.Visit}
    (hj : hist.points[j]? = some pt) (hv : pt.visit = some v) (hs : v.frameStart = true) :
    ∃ b c outer inside, c = pt.rootCommits ∧
      Frame.Run.eventsFrom v.node.run v.path v.kept true v.enclosing 0 = .visit v :: inside ∧
      frameWindow hist.points j v.path = (eventPoints b c outer inside).zipIdx (j + 1) := by
  obtain ⟨X, Y, b, root, hhist, hX, hrootAt, hcommit⟩ := place_in_root hist j pt v hj hv
  let c := Frame.settlementCommits root.frame root.outcome
  let E := Frame.Run.events root.run
  let i := j - X.length
  have hi : i < E.length := (List.getElem?_eq_some_iff.mp hrootAt).1
  have he : E = E.take i ++ .visit v :: E.drop (i + 1) := by
    rw [← (List.getElem?_eq_some_iff.mp hrootAt).2, ← List.drop_eq_getElem_cons hi,
      List.take_append_drop]
  obtain ⟨inside, after, hafter, hevents, hpaths, hstop⟩ :=
    subtree_contiguous root.running root.outcome root.run _ _ v he hs
  have he' : E = E.take i ++ .visit v :: (inside ++ after) := by rw [← hafter]; exact he
  let before := eventPoints b c [] (E.take i)
  let startOuter := outerAfter b c [] (E.take i)
  let outer := (eventPoint b c startOuter (.visit v)).2
  let pre := X ++ before ++ [(eventPoint b c startOuter (.visit v)).1]
  let reached := eventPoints b c outer inside
  let afterOuter := outerAfter b c outer inside
  let raw : Point :=
    { world := (exitWorld? root.outcome).getD root.running.state.world, block := b, kept := c,
      deleting := ((exitState? root.outcome).map selfDestructsOf).getD [] }
  let settled : Point :=
    { world := settledWorld root, block := b, restored := !c, deleting := settledDeleting root }
  have hsplit : hist.points = pre ++ reached ++ eventPoints b c afterOuter after ++ raw :: settled :: Y := by
    change hist.points = X ++ (eventPoints b c [] E ++ [raw, settled]) ++ Y at hhist
    rw [he', eventPoints_append, eventPoints, eventPoints_append] at hhist
    simpa only [pre, before, reached, startOuter, outer, afterOuter, List.append_assoc,
      List.cons_append, List.nil_append, List.singleton_append] using hhist
  have hpre : pre.length = j + 1 := by
    simp only [pre, before, List.length_append, List.length_singleton, eventPoints_length,
      List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
    omega
  have hin : ∀ p ∈ reached, ∃ π, p.path = some π ∧ v.path <+: π := by
    intro p hp
    obtain ⟨k, hp'⟩ := List.getElem?_of_mem hp
    obtain ⟨o, ev, hev, rfl⟩ := eventPoints_getElem b c inside outer k p hp'
    exact ⟨eventPath ev, eventPoint_path b c o ev, hpaths ev (List.mem_of_getElem? hev)⟩
  refine ⟨b, c, outer, inside, hcommit.symm, hevents, ?_⟩
  rcases hstop with hnil | ⟨caller, rest, idx, heq, hpath⟩
  · rw [hnil, eventPoints, List.append_nil] at hsplit
    exact frameWindow_split hsplit hpre hin (fun _ h => by cases h)
  · rw [heq, eventPoints, List.append_assoc (pre ++ reached), List.cons_append] at hsplit
    apply frameWindow_split hsplit hpre hin
    intro π hp hprefix
    rw [eventPoint_path, Option.some.injEq] at hp
    change caller.path = π at hp
    have hlen := hprefix.length_le
    rw [← hp, hpath, List.length_append, List.length_singleton] at hlen
    omega


/-- Window offsets preserve their original history indices. -/
theorem frameWindow_point {pts : List Point} {j i : Nat} {path : List Nat} {p : Point × Nat}
    (hp : (frameWindow pts j path)[i]? = some p) :
    pts[j + 1 + i]? = some p.1 ∧ p.2 = j + 1 + i := by
  have pre : frameWindow pts j path <+: pts.zipIdx.drop (j + 1) := List.takeWhile_prefix _
  have bound := (List.getElem?_eq_some_iff.mp hp).1
  have atDrop := List.prefix_iff_getElem?.mp pre i bound
  rw [← List.getElem?_eq_getElem bound, hp, List.getElem?_drop, List.getElem?_zipIdx,
    Nat.zero_add] at atDrop
  cases atPt : pts[j + 1 + i]? with
  | none => rw [atPt] at atDrop; cases atDrop
  | some pt =>
    rw [atPt, Option.map_some, Option.some.injEq] at atDrop
    exact ⟨congrArg (fun q => some q.1) atDrop, (congrArg Prod.snd atDrop).symm⟩

/-- If the places after a window member through a later place still extend the window path,
the later place is in the same window. -/
theorem frameWindow_extend {hist : History} {j : Nat} {path : List Nat} {site ret : hist.Place}
    (hsite : (hist.pt site, site.val) ∈ frameWindow hist.points j path) (hret : site < ret)
    (hpaths : ∀ p : hist.Place, site < p → p ≤ ret →
      ∃ π, (hist.pt p).path = some π ∧ path <+: π) :
    (hist.pt ret, ret.val) ∈ frameWindow hist.points j path := by
  let xs := hist.points.zipIdx.drop (j + 1)
  let accept : Point × Nat → Bool := fun (pt, _) =>
    match pt.path with | some π => path.isPrefixOf π | none => false
  let stop := xs.findIdx fun p => !accept p
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hsite
  have atSite := (frameWindow_point hi).2
  have hlow : j + 1 ≤ site.val := by omega
  have window : frameWindow hist.points j path = xs.take stop := List.takeWhile_eq_take_findIdx_not
  have hiStop : i < stop := by
    rw [window] at hi
    exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hi).1 (List.length_take_le _ _)
  let offset := ret.val - (j + 1)
  have atOffset (k : Nat) (p : hist.Place) (hp : p.val = j + 1 + k) :
      xs[k]? = some (hist.pt p, p.val) := by
    dsimp only [xs]
    rw [List.getElem?_drop, List.getElem?_zipIdx, Nat.zero_add, ← hp, getElem?_pt, Option.map_some]
  have hoffset : ret.val = j + 1 + offset := by
    change site.val < ret.val at hret
    dsimp only [offset]
    omega
  have hstop : offset < stop := by
    by_contra hlate
    have hlt : site.val < j + 1 + stop := by omega
    have hle : j + 1 + stop ≤ ret.val := by omega
    let p : hist.Place := ⟨j + 1 + stop, Nat.lt_of_le_of_lt hle ret.isLt⟩
    obtain ⟨π, hp, hpre⟩ := hpaths p hlt hle
    have hbad := xs.findIdx_of_getElem?_eq_some (p := fun q => !accept q) (atOffset stop p rfl)
    have hgood : accept (hist.pt p, p.val) = true := by
      dsimp only [accept]
      rw [hp, List.isPrefixOf_iff_prefix]
      exact hpre
    rw [hgood] at hbad
    cases hbad
  apply List.mem_of_getElem?
  rw [window, List.getElem?_take_of_lt hstop]
  exact atOffset offset ret hoffset

private theorem child_path_ne {r out} (t : Frame.Run r (.exit out)) (path : List Nat) (counter : Nat)
    (kept : Bool) (enc : List CallContext) {v : Frame.Run.Visit}
    (hm : .visit v ∈ Frame.Run.eventsFrom t (path ++ [counter]) kept true enc 0)
    (hp : v.path = path) : False := by
  have h := (eventsFrom_paths t (path ++ [counter]) kept true enc 0 (.visit v) hm).length_le
  change (path ++ [counter]).length ≤ v.path.length at h
  rw [hp, List.length_append, List.length_singleton] at h
  omega

private theorem eventsFrom_own_visit_kept {r out} (t : Frame.Run r (.exit out)) :
    ∀ path kept starts enc counter (v : Frame.Run.Visit),
      .visit v ∈ Frame.Run.eventsFrom t path kept starts enc counter → v.path = path → v.kept = kept := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit) (he : e = .exit out),
      ∀ path kept starts enc counter (v : Frame.Run.Visit),
        .visit v ∈ Frame.Run.eventsFrom (he ▸ t) path kept starts enc counter →
        v.path = path → v.kept = kept from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt step | callDoneEnd step enter resume =>
    intro out he path kept starts enc counter v hm _
    cases he
    rw [Frame.Run.eventsFrom, List.mem_singleton, Frame.Run.Event.visit.injEq] at hm
    cases hm
    rfl
  | next step rest ih | callDone step enter resume rest ih =>
    intro out he path kept starts enc counter v hm hp
    subst he
    rw [Frame.Run.eventsFrom, List.mem_cons, Frame.Run.Event.visit.injEq] at hm
    rcases hm with rfl | hm
    · rfl
    · exact ih _ rfl _ _ _ _ _ _ hm hp
  | callRan step enter child resume rest _ ih =>
    intro out he path kept starts enc counter v hm hp
    subst he
    rw [Frame.Run.eventsFrom, List.mem_cons, Frame.Run.Event.visit.injEq] at hm
    rcases hm with rfl | hm
    · rfl
    rcases List.mem_append.mp hm with hm | hm
    · exact (child_path_ne child _ _ _ _ hm hp).elim
    · rcases List.mem_cons.mp hm with impossible | hm
      · cases impossible
      · exact ih _ rfl _ _ _ _ _ _ hm hp
  | callRanEnd step enter child resume _ =>
    intro out he path kept starts enc counter v hm hp
    cases he
    rw [Frame.Run.eventsFrom, List.mem_cons, Frame.Run.Event.visit.injEq] at hm
    rcases hm with rfl | hm
    · rfl
    rcases List.mem_append.mp hm with hm | hm
    · exact (child_path_ne child _ _ _ _ hm hp).elim
    · rw [List.mem_singleton] at hm
      cases hm

/-- The history scan selects a kept call of the entered frame, at its original position. -/
theorem firstCall_at_entry {hist : History} {entry : hist.Place} {v : Frame.Run.Visit} {p : Point × Nat}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hk : v.kept = true) (hroot : (hist.pt entry).rootCommits = true)
    (hcall : firstCall hist.points entry.val v.path = some p) :
    ∃ (site : hist.Place) (caller : Frame.Run.Visit) (sp : Spawn),
      p = (hist.pt site, site.val) ∧ (hist.pt site).visit = some caller ∧ caller.path = v.path ∧
      spawnOf caller = some sp ∧ (hist.pt site).kept = true ∧
      (hist.pt site, site.val) ∈ frameWindow hist.points entry.val v.path := by
  have hm := List.mem_of_find?_eq_some hcall
  have hf := List.find?_some hcall
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hm
  obtain ⟨atPt, atIndex⟩ := frameWindow_point hi
  let site : hist.Place := ⟨entry.val + 1 + i, (List.getElem?_eq_some_iff.mp atPt).1⟩
  have sitePt := pt_of_getElem? atPt site.isLt
  have pairEq : p = (hist.pt site, site.val) := Prod.ext sitePt.symm atIndex
  change (match p.1.visit with
    | some caller => caller.path == v.path && (spawnOf caller).isSome
    | none => false) = true at hf
  cases hc : p.1.visit with
  | none => rw [hc] at hf; cases hf
  | some caller =>
    rw [hc, Bool.and_eq_true_iff, beq_iff_eq] at hf
    obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp hf.2
    obtain ⟨b, c, outer, inside, hcRoot, hevents, hwindow⟩ :=
      frameWindow_at_entry (getElem?_pt hist entry) hv hstart
    rw [hwindow, List.getElem?_zipIdx] at hi
    have helem : (eventPoints b c outer inside)[i]? = some p.1 := by
      cases hpt : (eventPoints b c outer inside)[i]? with
      | none => rw [hpt] at hi; cases hi
      | some pt =>
        rw [hpt, Option.map_some, Option.some.injEq] at hi
        exact congrArg (fun x => some x.1) hi
    obtain ⟨o, ev, hev, hpt⟩ := eventPoints_getElem b c inside outer i p.1 helem
    have hvisit : (hist.pt site).visit = some caller := sitePt ▸ hc
    obtain ⟨rfl, _⟩ := eventPoint_visit b c o ev caller (hpt ▸ hc)
    have hmem : .visit caller ∈ Frame.Run.eventsFrom v.node.run v.path v.kept true v.enclosing 0 := by
      rw [hevents]
      exact List.mem_cons_of_mem _ (List.mem_of_getElem? hev)
    have hcaller := (eventsFrom_own_visit_kept v.node.run _ _ _ _ _ caller hmem hf.1).trans hk
    have hkept : (hist.pt site).kept = true := by
      rw [sitePt, hpt]
      change caller.kept && c = true
      rw [hcaller, hcRoot, hroot]
      rfl
    exact ⟨site, caller, sp, pairEq, hvisit, hf.1, hsp, hkept, pairEq ▸ hm⟩

end Blanc.Chain
