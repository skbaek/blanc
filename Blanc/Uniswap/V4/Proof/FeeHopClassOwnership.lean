import Blanc.Uniswap.V4.Proof.FeeHopClass

/-! A fee update belongs to one entered occurrence of its frame. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem start_of_event_at_zero {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (kept starts : Bool)
    (enc : List CallContext) (counter : Nat) {v : Frame.Run.Visit}
    (h : (Frame.Run.eventsFrom t path kept starts enc counter)[0]? = some (.visit v))
    (hs : v.frameStart = true) : starts = true := by
  obtain ⟨tail, he⟩ := eventsFrom_head t path kept starts enc counter
  rw [he, List.getElem?_cons_zero, Option.some.injEq, Frame.Run.Event.visit.injEq] at h
  exact (congrArg Frame.Run.Visit.frameStart h).trans hs

private theorem child_not_same_path {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (path : List Nat) (counter : Nat)
    (kept : Bool) (enc : List CallContext) {v : Frame.Run.Visit}
    (h : .visit v ∈ Frame.Run.eventsFrom t (path ++ [counter]) kept true enc 0)
    (hp : v.path = path) : False := by
  have len := (eventsFrom_paths t _ _ _ _ _ (.visit v) h).length_le
  change (path ++ [counter]).length ≤ v.path.length at len
  rw [hp, List.length_append, List.length_singleton] at len
  omega

/-- On the path of the run itself, the only starting visit is its first. -/
private theorem same_path_start_first {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) :
    ∀ path kept starts enc counter j (v : Frame.Run.Visit),
      (Frame.Run.eventsFrom t path kept starts enc counter)[j]? = some (.visit v) →
      v.path = path → v.frameStart = true → j = 0 ∧ starts = true := by
  suffices aux : ∀ {r e} (t : Frame.Run r e) (out : Except Fault Frame.Exit) (he : e = .exit out),
      ∀ path kept starts enc counter j (v : Frame.Run.Visit),
        (Frame.Run.eventsFrom (he ▸ t) path kept starts enc counter)[j]? = some (.visit v) →
        v.path = path → v.frameStart = true → j = 0 ∧ starts = true from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt step | callDoneEnd step enter resume =>
    intro out he path kept starts enc counter j v h hp hs
    cases he
    cases j with
    | zero => exact ⟨rfl, start_of_event_at_zero _ _ _ _ _ _ h hs⟩
    | succ j =>
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ, List.getElem?_nil] at h
      cases h
  | next step rest ih | callDone step enter resume rest ih =>
    intro out he path kept starts enc counter j v h hp hs
    subst he
    cases j with
    | zero => exact ⟨rfl, start_of_event_at_zero _ _ _ _ _ _ h hs⟩
    | succ j =>
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      exact (Bool.false_ne_true (ih _ rfl _ _ false _ _ _ _ h hp hs).2).elim
  | callRan step enter child resume rest _ ih =>
    intro out he path kept starts enc counter j v h hp hs
    subst he
    cases j with
    | zero => exact ⟨rfl, start_of_event_at_zero _ _ _ _ _ _ h hs⟩
    | succ j =>
      rename_i r₀ f p pc cr raw st ihChild
      let middle := Frame.Run.eventsFrom child (path ++ [counter]) (kept && Frame.settlementCommits f raw)
        true (r₀.context :: enc) 0
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      by_cases hj : j < middle.length
      · rw [List.getElem?_append_left hj] at h
        exact (child_not_same_path child _ _ _ _ (List.mem_of_getElem? h) hp).elim
      · rw [List.getElem?_append_right (Nat.le_of_not_gt hj)] at h
        cases hsub : j - middle.length with
        | zero => rw [hsub, List.getElem?_cons_zero] at h; cases h
        | succ k =>
          rw [hsub, List.getElem?_cons_succ] at h
          exact (Bool.false_ne_true (ih _ rfl _ _ false _ _ _ _ h hp hs).2).elim
  | callRanEnd step enter child resume _ =>
    intro out he path kept starts enc counter j v h hp hs
    cases he
    cases j with
    | zero => exact ⟨rfl, start_of_event_at_zero _ _ _ _ _ _ h hs⟩
    | succ j =>
      rename_i r₀ f p pc cr raw out ihChild
      let middle := Frame.Run.eventsFrom child (path ++ [counter]) false true (r₀.context :: enc) 0
      rw [Frame.Run.eventsFrom, List.getElem?_cons_succ] at h
      by_cases hj : j < middle.length
      · rw [List.getElem?_append_left hj] at h
        exact (child_not_same_path child _ _ _ _ (List.mem_of_getElem? h) hp).elim
      · rw [List.getElem?_append_right (Nat.le_of_not_gt hj)] at h
        cases hsub : j - middle.length with
        | zero => rw [hsub, List.getElem?_cons_zero] at h; cases h
        | succ k =>
          rw [hsub, List.getElem?_cons_succ, List.getElem?_nil] at h
          cases h

private theorem window_contains_earlier {hist : History} {entry j q : hist.Place} {path : List Nat}
    (h : (hist.pt q, q.val) ∈ frameWindow hist.points entry.val path)
    (hlo : entry < j) (hhi : j ≤ q) :
    (hist.pt j, j.val) ∈ frameWindow hist.points entry.val path := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem h
  have hlen := (List.getElem?_eq_some_iff.mp hk).1
  have atQ := (frameWindow_point hk).2
  change q.val = entry.val + 1 + k at atQ
  let i := j.val - (entry.val + 1)
  have hi : i ≤ k := by
    have h : j.val ≤ q.val := hhi
    dsimp only [i]
    omega
  have hib := Nat.lt_of_le_of_lt hi hlen
  let pair := (frameWindow hist.points entry.val path)[i]
  have hpair : (frameWindow hist.points entry.val path)[i]? = some pair := List.getElem?_eq_getElem hib
  have hi' : entry.val + 1 + i = j.val := by
    have h : entry.val < j.val := hlo
    dsimp only [i]
    omega
  obtain ⟨atJ, idx⟩ := frameWindow_point hpair
  change hist.points[entry.val + 1 + i]? = some pair.1 at atJ
  rw [hi', getElem?_pt hist j, Option.some.injEq] at atJ
  have eq : pair = (hist.pt j, j.val) := Prod.ext atJ.symm (idx.trans hi')
  exact eq ▸ List.mem_of_getElem? hpair

private theorem entry_lt_window_member {hist : History} {entry q : hist.Place} {path : List Nat}
    (h : (hist.pt q, q.val) ∈ frameWindow hist.points entry.val path) : entry < q := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem h
  have atQ := (frameWindow_point hi).2
  change q.val = entry.val + 1 + i at atQ
  change entry.val < q.val
  omega

/-- An entered frame’s window has no second frame entry on its own path. -/
theorem no_same_path_entry_in_window {hist : History} {entry j : hist.Place}
    {v w : Frame.Run.Visit}
    (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true)
    (hw : (hist.pt j).visit = some w) (hsw : w.frameStart = true) (hp : w.path = v.path)
    (hmem : (hist.pt j, j.val) ∈ frameWindow hist.points entry.val v.path) : False := by
  obtain ⟨b, c, outer, inside, _, hE, hwnd⟩ :=
    frameWindow_at_entry (getElem?_pt hist entry) hv hs
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hmem
  rw [hwnd, List.getElem?_zipIdx] at hi
  have hpoint : (eventPoints b c outer inside)[i]? = some (hist.pt j) := by
    cases hpt : (eventPoints b c outer inside)[i]? with
    | none => rw [hpt] at hi; cases hi
    | some pt =>
      rw [hpt, Option.map_some, Option.some.injEq] at hi
      exact congrArg (fun z => some z.1) hi
  obtain ⟨o, ev, hev, hpt⟩ := eventPoints_getElem b c inside outer i (hist.pt j) hpoint
  obtain ⟨rfl, _⟩ := eventPoint_visit b c o ev w (hpt ▸ hw)
  have hidx : (Frame.Run.eventsFrom v.node.run v.path v.kept true v.enclosing 0)[i + 1]? = some (.visit w) := by
    rw [hE, List.getElem?_cons_succ]
    exact hev
  exact Nat.succ_ne_zero i (same_path_start_first v.node.run _ _ _ _ _ _ _ hidx hp hsw).1

/-- Two entered frame windows containing one point on both frames' own path have the same entry. -/
theorem frameWindow_unique_owner {hist : History} {a b q : hist.Place} {v w : Frame.Run.Visit}
    (ha : (hist.pt a).visit = some v) (hva : v.frameStart = true)
    (hb : (hist.pt b).visit = some w) (hwb : w.frameStart = true)
    (hpaths : v.path = w.path)
    (hma : (hist.pt q, q.val) ∈ frameWindow hist.points a.val v.path)
    (hmb : (hist.pt q, q.val) ∈ frameWindow hist.points b.val w.path) :
    a = b := by
  rcases lt_trichotomy a b with hab | he | hba
  · exact (no_same_path_entry_in_window ha hva hb hwb hpaths.symm
      (window_contains_earlier hma hab (entry_lt_window_member hmb).le)).elim
  · exact he
  · exact (no_same_path_entry_in_window hb hwb ha hva hpaths
      (window_contains_earlier hmb hba (entry_lt_window_member hma).le)).elim


/-- A credit-bearing entry updates at a point on its own path and inside its original window. -/
theorem eligible_update_in_frameWindow {hist : History} {p entry q : hist.Place}
    {key : PoolKey} {side : Side} (hyps : FeeHyps) (hr : ManagerRooted hist p) (hcov : UnderManagerForks hist) (hp : p ≤ entry)
    (hupdate : updOf hist.points entry.val (hist.pt entry) = some q.val)
    (hcredit : frameCredits hist.points key side entry.val (hist.pt entry) ≠ .ok []) :
    ∃ v, (hist.pt entry).visit = some v ∧ v.frameStart = true ∧ (hist.pt q).path = some v.path ∧
      (hist.pt q, q.val) ∈ frameWindow hist.points entry.val v.path ∧
      ((hist.pt q).closes = true ∨ ∃ w, (hist.pt q).visit = some w ∧ w.frameStart = false) := by
  obtain ⟨v, hv, hs, hk, hroot, hm, _, kind⟩ := eligible_of_frameCredits_ne_empty hcredit
  have hframe : frameUpdate hist.points entry.val v = q.val := by
    simpa only [updOf, hv, Option.map_some, Option.some.injEq] using hupdate
  obtain ⟨hmanager, _, _⟩ := hyps.frames hist hcov p entry.val v hr
    ⟨hp, hist.pt entry, getElem?_pt hist entry, hv, hs, hk, hroot, hm⟩
  refine ⟨v, hv, hs, ?_⟩
  have atUpdate (sel : Nat) (h : updatePlace hist.points entry.val v.path sel = q.val) :
      (hist.pt q).path = some v.path ∧
      (hist.pt q, q.val) ∈ frameWindow hist.points entry.val v.path ∧
      ((hist.pt q).closes = true ∨ ∃ w, (hist.pt q).visit = some w ∧ w.frameStart = false) := by
    obtain ⟨u, hu⟩ := fee_updateNode_exists hyps hr hcov hp hv hs hk hroot hm sel
    obtain ⟨actual, heq, _, _, hpath, hmem, hshape⟩ :=
      updatePlace_located_of_updateNode hv hs hk hroot (hyps.entryNotCall v.node hmanager) hu
    have eq : actual = q := Fin.ext (heq.trans h)
    subst actual
    exact ⟨hpath, hmem, hshape⟩
  rcases kind with ⟨hswap, _⟩ | hdon
  · exact atUpdate selBeforeSwap (by simpa only [frameUpdate, hswap, ↓reduceIte] using hframe)
  · have hnotSwap : calldataSelector v.node.start.context.calldata ≠ selSwap := by
      rw [hdon]
      decide +kernel
    unfold frameUpdate at hframe
    dsimp only at hframe
    rw [ite_eq_right hnotSwap, ite_eq_left hdon] at hframe
    exact atUpdate selBeforeDonate hframe

/-- At a particular history index there is at most one entry with a nonempty or failed credit
outcome. The owning entry is identified by its actual window rather than just its frame path. -/
theorem fee_credit_entry_unique {hist : History} {p a b q : hist.Place} {key : PoolKey} {side : Side}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hcov : UnderManagerForks hist) (hpa : p ≤ a) (hpb : p ≤ b)
    (hua : updOf hist.points a.val (hist.pt a) = some q.val)
    (hub : updOf hist.points b.val (hist.pt b) = some q.val)
    (ha : frameCredits hist.points key side a.val (hist.pt a) ≠ .ok [])
    (hb : frameCredits hist.points key side b.val (hist.pt b) ≠ .ok []) :
    a = b := by
  obtain ⟨v, hv, hs, hpathA, hmemA, _⟩ := eligible_update_in_frameWindow hyps hr hcov hpa hua ha
  obtain ⟨w, hw, ht, hpathB, hmemB, _⟩ := eligible_update_in_frameWindow hyps hr hcov hpb hub hb
  have eq : v.path = w.path := Option.some.inj (hpathA.symm.trans hpathB)
  exact frameWindow_unique_owner hv hs hw ht eq hmemA hmemB


/-- A frame's history window contains every place after its entry and through any of its
indexed visits, including the nested events before that visit. -/
theorem frameWindow_through_visit {hist : History} {entry q : hist.Place} {v : Frame.Run.Visit}
    {j off : Nat} {n : Frame.Run.Node}
    (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true)
    (hn : (Frame.Run.spine v.node.run)[j]? = some n) (hd : (spinePos v.node.run)[j]? = some off)
    (hlo : entry < q) (hhi : q.val ≤ entry.val + off) :
    (hist.pt q, q.val) ∈ frameWindow hist.points entry.val v.path := by
  obtain ⟨b, c, outer, inside, _, he, hw⟩ := frameWindow_at_entry (getElem?_pt hist entry) hv hs
  have hit := (spine_events v.node.run v.path v.kept true v.enclosing 0 j n off hn hd).1
  have hlen := (List.getElem?_eq_some_iff.mp hit).1
  rw [he, List.length_cons] at hlen
  let i := q.val - (entry.val + 1)
  have hqv : entry.val < q.val := hlo
  have hi : i < inside.length := by
    dsimp only [i]
    omega
  have hh : entry.val + 1 + i = q.val := by
    dsimp only [i]
    omega
  let pts := eventPoints b c outer inside
  have hib : i < pts.length := by rw [eventPoints_length]; exact hi
  let pt := pts[i]
  have hp : pts[i]? = some pt := List.getElem?_eq_getElem hib
  have atWindow : (frameWindow hist.points entry.val v.path)[i]? = some (pt, q.val) := by
    rw [hw, List.getElem?_zipIdx, hp, Option.map_some, hh]
  have hget := (frameWindow_point atWindow).1
  change hist.points[entry.val + 1 + i]? = some pt at hget
  rw [hh, getElem?_pt hist q, Option.some.injEq] at hget
  exact hget ▸ List.mem_of_getElem? atWindow

/-- An eligible update strictly inside a manager segment belongs to the entry of that segment. -/
theorem fee_credit_entry_inside_manager_segment {hist : History} {p entry candidate q : hist.Place}
    {key : PoolKey} {side : Side} {v : Frame.Run.Visit} {i k d : Nat}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hcov : UnderManagerForks hist) (hcandidate : p ≤ candidate)
    (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true)
    (hi : SegStart (Frame.Run.spine v.node.run) i) (hk : SegEnd (Frame.Run.spine v.node.run) i k)
    (hd : (spinePos v.node.run)[i]? = some d)
    (hlo : entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i < q.val)
    (hhi : q.val < entry.val + d + (k - i))
    (hu : updOf hist.points candidate.val (hist.pt candidate) = some q.val)
    (hcredit : frameCredits hist.points key side candidate.val (hist.pt candidate) ≠ .ok []) :
    candidate = entry := by
  obtain ⟨_, _, _, _, _, _, hvisit, _⟩ := segment_interior_visit hv hs hi hk hd hlo hhi
  have hp := (visit_frame hist q.val (hist.pt q) _ (getElem?_pt hist q) hvisit).2.1
  change (hist.pt q).path = some v.path at hp
  obtain ⟨_, _, off, hoff, hend, _⟩ := segment_bridge hist entry v hv hs i k hi hk
  rw [hd, Option.some.injEq] at hoff
  subst off
  obtain ⟨last, hlast, _⟩ := hk.2.1
  have hqlo : entry < q := by
    change entry.val < q.val
    omega
  have hmem := frameWindow_through_visit hv hs hlast hend hqlo (by omega)
  obtain ⟨w, hw, hwstart, hpath, hown, _⟩ := eligible_update_in_frameWindow hyps hr hcov hcandidate hu hcredit
  exact frameWindow_unique_owner hw hwstart hv hs (Option.some.inj (hpath.symm.trans hp)) hown hmem


private theorem segment_start_path {hist : History} {entry a : hist.Place} {v : Frame.Run.Visit}
    {i d : Nat} {n : Frame.Run.Node} (hv : (hist.pt entry).visit = some v)
    (hs : v.frameStart = true) (hn : (Frame.Run.spine v.node.run)[i]? = some n)
    (hd : (spinePos v.node.run)[i]? = some d)
    (ha : a.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i) :
    (hist.pt a).path = some v.path := by
  obtain ⟨_, placed, following⟩ := spine_bridge hist entry.val (hist.pt entry) v
    (getElem?_pt hist entry) hv hs
  unfold segStartOff at ha
  rw [hd, Option.getD_some] at ha
  split at ha
  · rename_i hprev
    obtain ⟨prev, hp, hran⟩ := Option.map_eq_some_iff.mp hprev.2
    have eq : i - 1 + 1 = i := by have := hprev.1; omega
    have hn' : (Frame.Run.spine v.node.run)[i - 1 + 1]? = some n := by rwa [eq]
    have hd' : (spinePos v.node.run)[i - 1 + 1]? = some d := by rwa [eq]
    have hb : i - 1 < (spinePos v.node.run).length := by
      have := (List.getElem?_eq_some_iff.mp hd).1
      omega
    let before := (spinePos v.node.run)[i - 1]
    have hbefore : (spinePos v.node.run)[i - 1]? = some before := List.getElem?_eq_getElem hb
    obtain ⟨gap, ⟨pt, hat, _, _, _, _, path, _⟩, _⟩ :=
      (following (i - 1) prev n before d hp hn' hbefore hd').2 hran
    have ha' : a.val = entry.val + d - 1 := by omega
    rw [← ha', getElem?_pt hist a, Option.some.injEq] at hat
    exact hat ▸ path
  · obtain ⟨pt, hat, _, _, _, path, _⟩ := placed i n d hn hd
    rw [← ha, getElem?_pt hist a, Option.some.injEq] at hat
    exact hat ▸ path

/-- Every eligible credit in the half-open interval of a located manager segment belongs
to that segment's frame. A contribution at the left return boundary has the caller's path. -/
theorem fee_credit_entry_on_manager_segment {hist : History} {p entry candidate a b q : hist.Place}
    {key : PoolKey} {side : Side} {v : Frame.Run.Visit} {i k d : Nat}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hcov : UnderManagerForks hist) (hcandidate : p ≤ candidate)
    (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true)
    (hi : SegStart (Frame.Run.spine v.node.run) i) (hk : SegEnd (Frame.Run.spine v.node.run) i k)
    (hd : (spinePos v.node.run)[i]? = some d)
    (ha : a.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i)
    (hb : b.val = entry.val + d + (k - i))
    (hlo : a ≤ q) (hhi : q < b)
    (hu : updOf hist.points candidate.val (hist.pt candidate) = some q.val)
    (hcredit : frameCredits hist.points key side candidate.val (hist.pt candidate) ≠ .ok []) :
    candidate = entry := by
  have hqlo : entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i ≤ q.val :=
    ha ▸ hlo
  have hqhi : q.val < entry.val + d + (k - i) := hb ▸ hhi
  rcases eq_or_lt_of_le hlo with rfl | hlt
  · have hpa : entry ≤ a := by change entry.val ≤ a.val; omega
    obtain ⟨w, hw, hwstart, hpath, hown, _⟩ :=
      eligible_update_in_frameWindow hyps hr hcov hcandidate hu hcredit
    rcases eq_or_lt_of_le hpa with rfl | hea
    · have hvpath := (visit_frame hist entry.val (hist.pt entry) v (getElem?_pt hist entry) hv).2.1
      have e : v.path = w.path := Option.some.inj (hvpath.symm.trans hpath)
      exact (no_same_path_entry_in_window hw hwstart hv hs e hown).elim
    · obtain ⟨last, hlast, _⟩ := hk.2.1
      have hlen := (List.getElem?_eq_some_iff.mp hlast).1
      have ib := Nat.lt_of_le_of_lt hk.1 hlen
      let n := (Frame.Run.spine v.node.run)[i]
      have hn : (Frame.Run.spine v.node.run)[i]? = some n := List.getElem?_eq_getElem ib
      have hap := segment_start_path hv hs hn hd ha
      obtain ⟨_, _, off, hoff, hkd, _⟩ := segment_bridge hist entry v hv hs i k hi hk
      rw [hd, Option.some.injEq] at hoff
      subst off
      have hmem := frameWindow_through_visit hv hs hlast hkd hea (by omega)
      exact frameWindow_unique_owner hw hwstart hv hs (Option.some.inj (hpath.symm.trans hap)) hown hmem
  · exact fee_credit_entry_inside_manager_segment hyps hr hcov hcandidate hv hs hi hk hd
      (by rw [← ha]; exact hlt) hqhi hu hcredit

end Blanc.V4.Proof
