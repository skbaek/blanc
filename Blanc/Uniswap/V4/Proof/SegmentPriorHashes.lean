import Blanc.Lift.Store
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

/-! ## Earlier segment starts of a located segment's frame -/

/-- A kept frame entry is a boundary. -/
theorem LocatedSegment.entryBoundary {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (seg : LocatedSegment hist p a b entry v prev n m) :
    Boundary hist p entry := by
  refine Or.inr (Or.inl ⟨seg.entryKept, ?_⟩)
  unfold Named
  split
  · trivial
  · exact Or.inr (Or.inr ⟨v, seg.entryVisit, Or.inl seg.entryStart⟩)

theorem LocatedSegment.entry_le {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (seg : LocatedSegment hist p a b entry v prev n m) :
    entry ≤ a := by
  obtain ⟨i, k, d, hs⟩ := seg.spine
  show entry.val ≤ a.val
  rw [hs.atStart]
  exact Nat.le_add_right _ _

/-- The hashes of the spine nodes before index `j` occur in the rooted history up to any place
after all of their visits. -/
private theorem spineHashes_before {hist : History} {p entry t : hist.Place} {v : Frame.Run.Visit}
    {j : Nat} {n₀ : Frame.Run.Node} (hpe : p ≤ entry) (hentry : (hist.pt entry).visit = some v)
    (hstart : v.frameStart = true) (hruns : RunsAs manager v.node.start.context = true)
    (hj : (Frame.Run.spine v.node.run)[j]? = some n₀)
    (hlt : ∀ j' d', j' < j → (spinePos v.node.run)[j']? = some d' → entry.val + d' < t.val) :
    ∀ P, Frame.Run.spine v.node.run = P ++ Frame.Run.spine n₀.run →
      ∀ x ∈ P.filterMap (fun w => hashedAt? (bare w)), x ∈ spanPre manager hist p t := by
  intro P hP x hx
  obtain ⟨hlen, placed, _⟩ := spine_bridge hist entry.val (hist.pt entry) v
    (getElem?_pt hist entry) hentry hstart
  have hfirst : (Frame.Run.spine v.node.run)[P.length]? = some n₀ := by
    rw [hP, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    exact spine_zero n₀.run
  have hPj := spine_index_unique v.node.run hfirst hj
  obtain ⟨w, hw, hhash⟩ := List.mem_filterMap.mp hx
  obtain ⟨j', hj', he⟩ := List.mem_iff_getElem.mp hw
  have hnode : (Frame.Run.spine v.node.run)[j']? = some w := by
    rw [hP, List.getElem?_append_left hj', List.getElem?_eq_getElem hj', he]
  have hjpos : j' < (spinePos v.node.run).length := by
    rw [hlen]
    exact (List.getElem?_eq_some_iff.mp hnode).1
  have hoff : (spinePos v.node.run)[j']? = some (spinePos v.node.run)[j'] := List.getElem?_eq_getElem hjpos
  obtain ⟨point, hp, hv, _⟩ := placed j' w _ hnode hoff
  have hbound := (List.getElem?_eq_some_iff.mp hp).1
  have hpoint := pt_of_getElem? hp hbound
  have hqt := hlt j' _ (hPj ▸ hj') hoff
  have hctx := spine_context v.node.run w (List.mem_of_getElem? hnode)
  have hpq : p.val ≤ entry.val + (spinePos v.node.run)[j'] := le_trans hpe (Nat.le_add_right _ _)
  unfold spanPre
  apply List.mem_filterMap.mpr
  refine ⟨(hist.pt ⟨_, hbound⟩, entry.val + (spinePos v.node.run)[j']), List.mem_filter.mpr
    ⟨List.mk_mem_zipIdx_iff_getElem?.mpr (getElem?_pt hist ⟨_, hbound⟩), ?_⟩, ?_⟩
  · exact decide_eq_true (show p.val ≤ _ ∧ _ ≤ t.val from ⟨hpq, hqt.le⟩)
  · dsimp only
    rw [hpoint, hv]
    change (if RunsAs manager w.start.context = true then
      hashedAt? (spineVisit w v.path v.kept true v.enclosing j') else none) = some x
    rw [hctx, ite_eq_left hruns]
    exact hhash

/-- **An earlier segment start of a located segment's frame is a boundary of the history.** For a
segment start `n₀` of the frame at or before the located segment's start `n`, some boundary `t`
between the frame's entry and the segment's start holds `n₀`'s world, and the hashes of the spine
before `n₀` occur in the rooted history up to `t`: the entry itself, the return boundary after a
call that ran code, or the visit of a call that finished at entry. -/
theorem LocatedSegment.priorStart {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    (h : LocatedSegment hist p a b entry v prev n m) (ha : Boundary hist p a)
    {prev₀ : Option Frame.Run.Node} {n₀ : Frame.Run.Node}
    (start : SegStartDone v.node prev₀ n₀) (before : n ∈ Frame.Run.spine n₀.run) :
    ∃ t : hist.Place, entry ≤ t ∧ t ≤ a ∧ Boundary hist p t ∧ hist.world t = nodeWorldN n₀ ∧
      ∀ P, Frame.Run.spine v.node.run = P ++ Frame.Run.spine n₀.run →
        ∀ x ∈ P.filterMap (fun w => hashedAt? (bare w)), x ∈ spanPre manager hist p t := by
  by_cases hnn : n₀ = n
  · subst hnn
    exact ⟨a, h.entry_le, le_refl _, ha, h.link.worldA, h.priorSpineHashes⟩
  obtain ⟨i, k, d, hi⟩ := h.spine
  obtain ⟨hlen, placed, edges⟩ := spine_bridge hist entry.val (hist.pt entry) v
    (getElem?_pt hist entry) h.entryVisit h.entryStart
  have hmem : n₀ ∈ Frame.Run.spine v.node.run := by
    rcases start with ⟨-, rfl⟩ | ⟨c, -, hc, -, hcn⟩ | ⟨-, hn, -⟩
    · exact List.mem_of_getElem? (spine_zero v.node.run)
    · obtain ⟨jc, hjc⟩ := List.mem_iff_getElem?.mp hc
      have hd := spine_drop v.node.run jc c hjc
      rw [Blanc.Lift.spine_of_parentNext_some hcn] at hd
      exact List.mem_of_mem_drop (hd ▸ List.mem_cons_of_mem _ (List.mem_of_getElem? (spine_zero n₀.run)))
    · exact hn
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hmem
  have hji : j < i := by
    obtain ⟨i', hji', hi'⟩ := mem_spine_drop v.node.run hj before
    have hii := spine_index_unique v.node.run hi' hi.first
    subst hii
    rcases Nat.lt_or_eq_of_le hji' with hlt | heq
    · exact hlt
    · subst heq
      exact absurd (Option.some.inj (hj.symm.trans hi')) hnn
  have hjpos : j < (spinePos v.node.run).length := by
    rw [hlen]
    exact (List.getElem?_eq_some_iff.mp hj).1
  have hdj : (spinePos v.node.run)[j]? = some (spinePos v.node.run)[j] := List.getElem?_eq_getElem hjpos
  have hja : entry.val + (spinePos v.node.run)[j] < a.val := by
    rw [hi.atStart]
    exact Nat.add_lt_add_left (offset_lt_segment_start v.node.run hdj hi.offset hji) _
  have hbefore : ∀ j' d', j' < j → (spinePos v.node.run)[j']? = some d' → d' < (spinePos v.node.run)[j] :=
    fun j' d' hlt hd => offset_lt_of_index_lt v.node.run hd hdj hlt
  rcases start with ⟨-, rfl⟩ | ⟨c, -, hc, hran, hcn⟩ | ⟨-, -, hdone⟩
  · have hj0 := spine_index_unique v.node.run hj (spine_zero v.node.run)
    refine ⟨entry, le_refl _, h.entry_le, h.entryBoundary,
      visit_world hist entry.val (hist.pt entry) v (getElem?_pt hist entry) h.entryVisit, ?_⟩
    exact spineHashes_before h.fromRoot h.entryVisit h.entryStart h.runsAs hj
      (fun j' _ hlt _ => absurd hlt (by omega))
  · obtain ⟨jc, hjc⟩ := List.mem_iff_getElem?.mp hc
    have hsucc : (Frame.Run.spine v.node.run)[jc + 1]? = some n₀ := by
      have hd := spine_drop v.node.run jc c hjc
      rw [Blanc.Lift.spine_of_parentNext_some hcn] at hd
      have h1 : ((Frame.Run.spine v.node.run).drop jc)[1]? = some n₀ := by
        rw [← hd]
        exact spine_zero n₀.run
      rwa [List.getElem?_drop] at h1
    have hjj : j = jc + 1 := spine_index_unique v.node.run hj hsucc
    subst hjj
    have hcpos : jc < (spinePos v.node.run).length := by omega
    have hcoff : (spinePos v.node.run)[jc]? = some (spinePos v.node.run)[jc] := List.getElem?_eq_getElem hcpos
    obtain ⟨hgap, ⟨pt, hpt, hcl, -, hw, hfr, -, hk, -, -⟩, -⟩ := (edges jc c n₀ _ _ hjc hj hcoff hdj).2 hran
    have hbound := (List.getElem?_eq_some_iff.mp hpt).1
    have hptt := pt_of_getElem? hpt hbound
    refine ⟨⟨_, hbound⟩, ?_, ?_, ?_, ?_, ?_⟩
    · show entry.val ≤ entry.val + _ - 1
      omega
    · show entry.val + _ - 1 ≤ a.val
      omega
    · refine Or.inr (Or.inl ⟨by rw [hptt, hk]; exact h.entryKept, ?_⟩)
      unfold Named
      rw [hptt, hfr]
      exact Or.inr (Or.inl hcl)
    · change (hist.pt _).world = _
      rw [hptt]
      exact hw
    · refine spineHashes_before h.fromRoot h.entryVisit h.entryStart h.runsAs hj (fun j' d' hlt hd => ?_)
      have hle : d' ≤ (spinePos v.node.run)[jc] := by
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt) with hl | rfl
        · exact (offset_lt_of_index_lt v.node.run hd hcoff hl).le
        · exact Nat.le_of_eq (Option.some.inj (hd.symm.trans hcoff))
      show _ < entry.val + _ - 1
      omega
  · obtain ⟨pt, hpt, hv, hw, hfr, -, hk, -, -, -⟩ := placed j n₀ _ hj hdj
    have hbound := (List.getElem?_eq_some_iff.mp hpt).1
    have hptt := pt_of_getElem? hpt hbound
    refine ⟨⟨_, hbound⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact Nat.le_add_right _ _
    · exact hja.le
    · refine Or.inr (Or.inl ⟨by rw [hptt, hk]; exact h.entryKept, ?_⟩)
      unfold Named
      rw [hptt, hfr]
      refine Or.inr (Or.inr ⟨_, hv, Or.inr (Or.inl ?_)⟩)
      rw [spawn_flag]
      exact call_flag_of_done hdone
    · change (hist.pt _).world = _
      rw [hptt]
      exact hw
    · exact spineHashes_before h.fromRoot h.entryVisit h.entryStart h.runsAs hj
        (fun j' d' hlt hd => Nat.add_lt_add_left (hbefore j' d' hlt hd) _)

end Blanc.V4.Proof
