import Blanc.Uniswap.V4.Proof.SegmentLink

/-! Locate each hash before a segment's first spine instruction in the rooted history prefix. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

private theorem increasing_offsets_cons {ds : List Nat} (h : ds.Pairwise (· < ·)) {gap : Nat}
    (hp : 0 < gap) : (0 :: ds.map (· + gap)).Pairwise (· < ·) := by
  rw [List.pairwise_cons, List.pairwise_map]
  refine ⟨?_, h.imp (fun h => Nat.add_lt_add_right h gap)⟩
  intro d hd
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hd
  omega

private theorem increasing_spine_offsets {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) : (spinePos t).Pairwise (· < ·) := by
  suffices aux : ∀ {r : Frame.Running} {endN : Frame.Run.End} (t : Frame.Run r endN)
      (o : Except Fault Frame.Exit) (h : endN = .exit o), (spinePos (h ▸ t)).Pairwise (· < ·)
    from aux t out rfl
  intro r endN t
  induction t with
  | stop => intro o h; cases h
  | halt | callDoneEnd | callRanEnd =>
    intro o h
    cases h
    rw [spinePos]
    exact List.pairwise_singleton _ _
  | next _ next ih | callDone _ _ _ next ih =>
    intro o h
    cases h
    rw [spinePos]
    exact increasing_offsets_cons (ih o rfl) (by decide)
  | callRan _ _ child _ next _ ih =>
    intro o h
    cases h
    rw [spinePos]
    exact increasing_offsets_cons (ih o rfl) (by omega)

private theorem offset_lt_of_index_lt {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {i j d e : Nat}
    (hd : (spinePos t)[i]? = some d) (he : (spinePos t)[j]? = some e) (hij : i < j) :
    d < e := by
  obtain ⟨hi, hdi⟩ := List.getElem?_eq_some_iff.mp hd
  obtain ⟨hj, hej⟩ := List.getElem?_eq_some_iff.mp he
  rw [← hdi, ← hej]
  exact List.pairwise_iff_getElem.mp (increasing_spine_offsets t) i j hi hj hij

private theorem offset_lt_segment_start {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {j i dj di : Nat}
    (hj : (spinePos t)[j]? = some dj) (hi : (spinePos t)[i]? = some di) (hji : j < i) :
    dj < segStartOff (Frame.Run.spine t) (spinePos t) i := by
  unfold segStartOff
  rw [hi, Option.getD_some]
  split
  · rename_i hreturn
    obtain ⟨prev, hp, hran⟩ := Option.map_eq_some_iff.mp hreturn.2
    have hb := (List.getElem?_eq_some_iff.mp hi).1
    have hprevIdx : i - 1 < (spinePos t).length := by omega
    let dprev := (spinePos t)[i - 1]
    have hprev : (spinePos t)[i - 1]? = some dprev := List.getElem?_eq_getElem hprevIdx
    have hi' : (spinePos t)[i - 1 + 1]? = some di := by
      rw [Nat.sub_add_cancel hreturn.1]
      exact hi
    have hgap := ((spine_events t [] true true [] 0 (i - 1) prev dprev hp hprev).2 di hi').2 hran |>.1
    have hle : dj ≤ dprev := by
      rcases Nat.eq_or_lt_of_le (show j ≤ i - 1 by omega) with heq | hlt
      · rw [heq, hprev, Option.some.injEq] at hj
        exact Nat.le_of_eq hj.symm
      · exact (offset_lt_of_index_lt t hj hprev hlt).le
    omega
  · exact offset_lt_of_index_lt t hj hi hji

/-- A spine visit strictly before the first node lies strictly before the segment boundary.
A resumed segment starts at the return boundary, which is after the preceding call visit. -/
theorem SegmentSpineAt.priorVisit {hist : History} {entry a b : hist.Place} {v : Frame.Run.Visit}
    {i k d j : Nat} {n m w : Frame.Run.Node}
    (h : SegmentSpineAt hist entry a b v i k d n m)
    (hentry : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hw : (Frame.Run.spine v.node.run)[j]? = some w) (hj : j < i) :
    ∃ l : hist.Place, entry ≤ l ∧ l < a ∧
      (hist.pt l).visit = some (spineVisit w v.path v.kept true v.enclosing j) := by
  obtain ⟨hlen, placed, _⟩ := spine_bridge hist entry.val (hist.pt entry) v
    (getElem?_pt hist entry) hentry hstart
  have hjpos : j < (spinePos v.node.run).length := by
    rw [hlen]
    exact (List.getElem?_eq_some_iff.mp hw).1
  let offset := (spinePos v.node.run)[j]
  have hoff : (spinePos v.node.run)[j]? = some offset := List.getElem?_eq_getElem hjpos
  have hlt := offset_lt_segment_start v.node.run hoff h.offset hj
  obtain ⟨point, hp, hv, _⟩ := placed j w offset hw hoff
  have hbound := (List.getElem?_eq_some_iff.mp hp).1
  let l : hist.Place := ⟨entry.val + offset, hbound⟩
  have hpoint := pt_of_getElem? hp hbound
  refine ⟨l, Nat.le_add_right _ _, ?_, ?_⟩
  · change entry.val + offset < a.val
    rw [h.atStart]
    exact Nat.add_lt_add_left hlt _
  · change (hist.pt ⟨entry.val + offset, hbound⟩).visit = _
    rw [hpoint]
    exact hv

/-- All hashes from the actual frame's spine strictly before this segment's first node
already occur in the rooted manager history at the segment start. -/
theorem LocatedSegment.priorSpineHashes {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (h : LocatedSegment hist p a b entry v prev n m) :
    ∀ P, Frame.Run.spine v.node.run = P ++ Frame.Run.spine n.run →
      ∀ x ∈ P.filterMap (fun w => hashedAt? (bare w)), x ∈ spanPre manager hist p a := by
  intro P hP x hx
  obtain ⟨i, k, d, hi⟩ := h.spine
  have hfirst : (Frame.Run.spine v.node.run)[P.length]? = some n := by
    rw [hP, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact spine_zero n.run
  have hlen := spine_index_unique v.node.run hfirst hi.first
  obtain ⟨w, hw, hhash⟩ := List.mem_filterMap.mp hx
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hw
  have hnode : (Frame.Run.spine v.node.run)[j]? = some w := by
    rw [hP, List.getElem?_append_left hj, List.getElem?_eq_getElem hj, he]
  obtain ⟨q, hentry, hqa, hv⟩ := hi.priorVisit h.entryVisit h.entryStart hnode (hlen ▸ hj)
  have hctx := spine_context v.node.run w (List.mem_of_getElem? hnode)
  have hpq : p ≤ q := h.fromRoot.trans hentry
  unfold spanPre
  apply List.mem_filterMap.mpr
  refine ⟨(hist.pt q, q.val), List.mem_filter.mpr
    ⟨List.mk_mem_zipIdx_iff_getElem?.mpr (getElem?_pt hist q), ?_⟩, ?_⟩
  · exact decide_eq_true (show p.val ≤ q.val ∧ q.val ≤ a.val from ⟨hpq, hqa.le⟩)
  · dsimp only
    rw [hv]
    change (if RunsAs manager w.start.context = true then
      hashedAt? (spineVisit w v.path v.kept true v.enclosing j) else none) = some x
    rw [hctx, ite_eq_left h.runsAs]
    exact hhash

/-- Seeds preserve the actual prior frame hashes supplied by the rooted history. -/
theorem LocatedSegment.priorSpineHashes_seeded {hist : History} {p a b entry : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (h : LocatedSegment hist p a b entry v prev n m) (L : Finset Bytes) :
    ∀ P, Frame.Run.spine v.node.run = P ++ Frame.Run.spine n.run →
      ∀ x ∈ P.filterMap (fun w => hashedAt? (bare w)), x ∈ seeded hist p L a := by
  intro P hP x hx
  exact List.mem_append_right _ (h.priorSpineHashes P hP x hx)

end Blanc.V4.Proof
