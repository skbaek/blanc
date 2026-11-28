import Blanc.Uniswap.V4.Proof.SegmentLocksScan

/-! Discharge a located manager segment's incoming-call identity from the actual history. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem exit_open_frames (b : Nat) (c : Bool) (o : List (List Address)) (v : Frame.Run.Visit) :
    (eventPoint b c o (.exit v)).1.openFrames = v.node.start.context :: v.enclosing := by
  unfold eventPoint
  dsimp only
  split <;> rfl

/-- A frame and its enclosing calls stay open throughout all of its run's events. -/
theorem events_open_depth : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (out : Except Fault Frame.Exit) (he : e = .exit out) (path : List Nat) (kept starts : Bool)
    (enc : List CallContext) (counter : Nat) (ev : Frame.Run.Event),
    ev ∈ Frame.Run.eventsFrom (he ▸ t) path kept starts enc counter →
    ∀ b c o, enc.length + 1 ≤ (eventPoint b c o ev).1.openFrames.length := by
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt | callDoneEnd =>
    intro out he path kept starts enc counter ev hev b c o
    cases he
    rw [Frame.Run.eventsFrom] at hev
    obtain rfl := List.mem_singleton.mp hev
    exact le_refl _
  | next hs rest ih =>
    intro out he path kept starts enc counter ev hev b c o
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hrest
    · exact le_refl _
    · exact ih out rfl _ _ _ _ _ ev hrest b c o
  | callDone hs entered resume rest ih =>
    intro out he path kept starts enc counter ev hev b c o
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hrest
    · exact le_refl _
    · exact ih out rfl _ _ _ _ _ ev hrest b c o
  | callRan hs entered child resume rest ihc ihr =>
    intro out he path kept starts enc counter ev hev b c o
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hrest
    · exact le_refl _
    · rcases List.mem_append.mp hrest with inside | after
      · have hinner := ihc _ rfl _ _ _ _ _ ev inside b c o
        rw [List.length_cons] at hinner
        omega
      · rcases List.mem_cons.mp after with rfl | later
        · rw [exit_open_frames, List.length_cons]
        · exact ihr out rfl _ _ _ _ _ ev later b c o
  | callRanEnd hs entered child resume ihc =>
    intro out he path kept starts enc counter ev hev b c o
    cases he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hrest
    · exact le_refl _
    · rcases List.mem_append.mp hrest with inside | after
      · have hinner := ihc _ rfl _ _ _ _ _ ev inside b c o
        rw [List.length_cons] at hinner
        omega
      · obtain rfl := List.mem_singleton.mp after
        rw [exit_open_frames, List.length_cons]

private theorem start_open_frames {hist : History} {a b entry : hist.Place} {v : Frame.Run.Visit}
    {i k d : Nat} {n m : Frame.Run.Node} (h : SegmentSpineAt hist entry a b v i k d n m)
    (hv : (hist.pt entry).visit = some v) (hvs : v.frameStart = true) :
    (hist.pt a).openFrames = v.node.start.context :: v.enclosing := by
  obtain ⟨bn, c, _, _, place⟩ := frame_points (getElem?_pt hist entry) hv hvs
  have hloc := h.atStart
  unfold segStartOff at hloc
  rw [h.offset, Option.getD_some] at hloc
  split at hloc
  · rename_i hr
    obtain ⟨prev, hprev, hrun⟩ := Option.map_eq_some_iff.mp hr.2
    have hd₀ : i - 1 < (spinePos v.node.run).length := by
      rw [spinePos_length]
      exact (List.getElem?_eq_some_iff.mp hprev).1
    let d₀ := (spinePos v.node.run)[i - 1]
    have hdp : (spinePos v.node.run)[i - 1]? = some d₀ := List.getElem?_eq_getElem hd₀
    have hdn : (spinePos v.node.run)[i - 1 + 1]? = some d := by
      rw [Nat.sub_add_cancel hr.1]
      exact h.offset
    have hsucc := ((spine_events v.node.run v.path v.kept true v.enclosing 0 (i - 1) prev d₀ hprev hdp).2
      d hdn).2 hrun
    obtain ⟨o, pt⟩ := place (d - 1) _ hsucc.2.1
    rw [← hloc, getElem?_pt hist a, Option.some.injEq] at pt
    rw [pt, exit_open_frames]
    have hctx := spine_context v.node.run prev (List.mem_of_getElem? hprev)
    change prev.start.context :: v.enclosing = _
    rw [hctx]
  · have he := (spine_events v.node.run v.path v.kept true v.enclosing 0 i n d h.first h.offset).1
    obtain ⟨o, pt⟩ := place d _ he
    rw [← hloc, getElem?_pt hist a, Option.some.injEq] at pt
    rw [pt]
    have hctx := spine_context v.node.run n (List.mem_of_getElem? h.first)
    change n.start.context :: v.enclosing = _
    rw [hctx]

private theorem frame_depth_through_start {hist : History} {a b entry j : hist.Place} {v : Frame.Run.Visit}
    {i k d : Nat} {n m : Frame.Run.Node} (h : SegmentSpineAt hist entry a b v i k d n m)
    (hv : (hist.pt entry).visit = some v) (hvs : v.frameStart = true) (hej : entry ≤ j) (hja : j ≤ a) :
    v.enclosing.length + 1 ≤ (hist.pt j).openFrames.length := by
  have ha : a.val ≤ entry.val + d := by
    rw [h.atStart]
    unfold segStartOff
    rw [h.offset, Option.getD_some]
    split <;> omega
  let E := Frame.Run.eventsFrom v.node.run v.path v.kept true v.enclosing 0
  have hd : d < E.length :=
    (List.getElem?_eq_some_iff.mp (spine_events v.node.run v.path v.kept true v.enclosing 0 i n d h.first h.offset).1).1
  have he : entry.val ≤ j.val := hej
  have hj : j.val ≤ a.val := hja
  have hj' : j.val - entry.val < E.length := by omega
  let ev := E[j.val - entry.val]
  have whereEv : E[j.val - entry.val]? = some ev := List.getElem?_eq_getElem hj'
  obtain ⟨bn, c, _, _, place⟩ := frame_points (getElem?_pt hist entry) hv hvs
  obtain ⟨o, pt⟩ := place (j.val - entry.val) ev whereEv
  rw [show entry.val + (j.val - entry.val) = j.val by omega, getElem?_pt hist j, Option.some.injEq] at pt
  rw [pt]
  exact events_open_depth v.node.run v.node.exit rfl v.path v.kept true v.enclosing 0 ev
    (List.mem_of_getElem? whereEv) bn c o

private theorem scan_start_length {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m)
    (quiet : IsCallNode v.node = false) (tok : Address) (bal : World → Nat) :
    (scanBody (scan hist tok bal p a)).length = v.enclosing.length := by
  obtain ⟨i, k, d, placed⟩ := h.spine
  have frames := start_open_frames placed h.entryVisit h.entryStart
  have size := scanBody_length hist a manager tok bal p.val
  change (scanBody (scan hist tok bal p a)).length = _ at size
  rw [frames, List.tail_cons] at size
  refine size.trans ?_
  have hs := h.startSite
  cases hs with
  | entry eq =>
    subst a
    rw [h.entryVisit, Option.bind_some]
    cases hsp : spawnOf v with
    | none => rfl
    | some sp => rw [isCallNode_of_spawn hsp] at quiet; cases quiet
  | @done w hv hd =>
    rw [hv, Option.bind_some]
    unfold IsDoneCall at hd
    unfold spawnOf
    cases hh : w.node.head <;> rw [hh] at hd <;> try cases hd
    rfl
  | @returned j w hp hj hv hc path inside =>
    rw [(exit_point_shape hist a.val (hist.pt a) (getElem?_pt hist a) hc).2]
    rfl

private theorem scanBody_at_least_depth (hist : History) (j : hist.Place) (tok : Address)
    (bal : World → Nat) (p : hist.Place) :
    (hist.pt j).openFrames.length - 1 ≤ (scanBody (scan hist tok bal p j)).length := by
  unfold scan
  rw [scanBody_length]
  cases (hist.pt j).visit.bind spawnOf with
  | none => rw [List.length_tail]
  | some sp =>
    dsimp only
    split
    · rw [List.length_tail]
    · omega

/-- The actual incoming entry, when present, stays as the first non-marker up through the
segment's starting boundary. -/
theorem LocatedSegment.enclosingCall {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m)
    (quiet : IsCallNode v.node = false) (tok : Address) (bal : World → Nat) :
    EnclosingCall v.node (scan hist tok bal p a).stack := by
  obtain ⟨i, k, d, placed⟩ := h.spine
  obtain ⟨M, T, hs, hM, hT⟩ := scan_split manager tok bal p.val hist (a.val + 1)
  change (scan hist tok bal p a).stack = M ++ T at hs
  have hbody := scanBody_split hs hM hT
  have len := scan_start_length h quiet tok bal
  rw [hbody, List.length_map] at len
  rcases frame_entry_site h.entryVisit h.entryStart with root | ⟨j, w, sp, next, hv, hsp, hnot, hent, enc⟩
  · rw [root] at len
    have hnil := List.length_eq_zero_iff.mp len
    rw [hnil, List.append_nil] at hs
    rw [hs]
    exact Or.inl hM
  obtain ⟨e, U, hstack, _, _, he, hU⟩ := scan_visit_spawn hv hsp manager tok bal p.val
  have hnot' : e.sp.atEntry = false := he ▸ hnot
  have bodyJ : scanBody (scan hist tok bal p j) = (e :: U).map Open.shape :=
    scanBody_split (M := []) hstack (nil_all_open _) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hnot'
      · exact hU x hx)
  have hlenJ : ((e :: U).map Open.shape).length = v.enclosing.length := by
    have hsites := congrArg List.length (scan_frames manager tok bal p.val hist j).1
    rw [List.length_map, hstack] at hsites
    unfold Point.openSites at hsites
    rw [hv, Option.bind_some, hsp] at hsites
    dsimp only at hsites
    rw [List.length_map, hsites, visit_point hist j.val (hist.pt j) w (getElem?_pt hist j) hv, enc]
  have hentry : entry.val ≤ a.val := by rw [placed.atStart]; omega
  have hja : j ≤ a := by change j.val ≤ a.val; omega
  have hkeep := scanBody_interval hja manager tok bal p.val
    (by change _ <:+ scanBody (scan hist tok bal p j); rw [bodyJ]) (by
      intro l hjl hla
      have hel : entry ≤ l := by change entry.val ≤ l.val; have hl : j.val < l.val := hjl; omega
      rw [hlenJ]
      have hlow := frame_depth_through_start placed h.entryVisit h.entryStart hel hla
      have hs := scanBody_at_least_depth hist l tok bal p
      change _ ≤ (scanBody (scan hist tok bal p l)).length
      omega)
  change (e :: U).map Open.shape <:+ scanBody (scan hist tok bal p a) at hkeep
  rw [hbody] at hkeep
  have equal := hkeep.eq_of_length (by rw [hlenJ, List.length_map, len])
  cases T with
  | nil => cases equal
  | cons e' T =>
    rw [List.map_cons, List.map_cons, List.cons.injEq] at equal
    have spawn := congrArg Shape.sp equal.1
    change e.sp = e'.sp at spawn
    exact Or.inr ⟨M, e', T, hs, hM, hT e' List.mem_cons_self, spawn ▸ (he.symm ▸ hent)⟩

/-- The end of a located manager segment has all the stack lock facts. -/
theorem LocatedSegment.endpointStackLocks {hist : History} {p a b entry : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    {tok : Address} {bal : World → Nat} {S : List Bytes} {G G' : Ghost}
    (h : LocatedSegment hist p a b entry v prev n m) (hab : a < b)
    (effect : SegmentEffectStatic v.node S prev n m G G') (locks : StackLocks hist tok bal p a)
    (quiet : IsCallNode v.node = false) (code : ManagerCoded hist b) : StackLocks hist tok bal p b :=
  h.endpointStackLocks_of_caller hab effect locks (h.enclosingCall quiet tok bal) code

end Blanc.V4.Proof
