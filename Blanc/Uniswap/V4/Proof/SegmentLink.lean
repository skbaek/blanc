import Blanc.Chain.SegmentBridge
import Blanc.Chain.SegmentBridgeEnd
import Blanc.Chain.SegmentBridgeReturn
import Blanc.Chain.SegmentBridgeRoot
import Blanc.Chain.HistoryFrames
import Blanc.Lift.NodeKinds
import Blanc.Uniswap.V4.Proof.SolvencyNodes
import Blanc.Uniswap.V4.Proof.SolvencySegmentCore

/-!
# The link from a located segment to the solvency step

The history bridge reads the two worlds and the segment's inclusive preimages.
A boundary with no hash contribution lets the segment append those preimages
to the existing prefix.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- The spine indices and history places of the endpoints of a manager segment. -/
structure SegmentSpineAt (hist : History) (entry a b : hist.Place) (v : Frame.Run.Visit)
    (i k d : Nat) (n m : Frame.Run.Node) : Prop where
  first : (Frame.Run.spine v.node.run)[i]? = some n
  last : (Frame.Run.spine v.node.run)[k]? = some m
  segStart : SegStart (Frame.Run.spine v.node.run) i
  segEnd : SegEnd (Frame.Run.spine v.node.run) i k
  offset : (spinePos v.node.run)[i]? = some d
  atStart : a.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i
  atEnd : b.val = entry.val + d + (k - i)
  doneAtStart : IsDoneCall n = true → a.val = entry.val + d

/-- The occurrence in the history that supplies a segment's initial call, if it has one. -/
inductive SegmentStartSite (hist : History) (p a entry : hist.Place) : Option Frame.Run.Node → Prop
  | entry (h : a = entry) : SegmentStartSite hist p a entry none
  | done {w : Frame.Run.Visit} (hv : (hist.pt a).visit = some w) (hd : IsDoneCall w.node = true) :
      SegmentStartSite hist p a entry (some w.node)
  | returned {j : hist.Place} {w : Frame.Run.Visit} (hp : p ≤ j) (hj : j < a)
      (hv : (hist.pt j).visit = some w) (hc : (hist.pt a).closes = true)
      (path : (hist.pt a).path = some w.path)
      (inside : ∀ l : hist.Place, j < l → l < a →
        ∃ path, (hist.pt l).path = some path ∧ w.path.length < path.length) :
      SegmentStartSite hist p a entry (some w.node)

/-- A manager segment tied to its actual kept frame entry in the history. -/
structure LocatedSegment (hist : History) (p a b entry : hist.Place) (v : Frame.Run.Visit)
    (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) : Prop where
  fromRoot : p ≤ entry
  entryVisit : (hist.pt entry).visit = some v
  entryStart : v.frameStart = true
  entryKept : (hist.pt entry).kept = true
  runsAs : RunsAs manager v.node.start.context = true
  spine : ∃ i k d, SegmentSpineAt hist entry a b v i k d n m
  start : SegStartDone v.node prev n
  startSite : SegmentStartSite hist p a entry prev
  finish : SegEndN n m
  link : SegLink hist p a b n m

theorem LocatedSegment.rawFinished {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m) :
    Frame.rawFinished v.node.exit = true := by
  have hk := h.entryKept
  rw [(point_shape hist entry).visitKept v h.entryVisit, Bool.and_eq_true_iff] at hk
  exact hist.kept_visit_finished h.entryVisit hk.1 hk.2

theorem LocatedSegment.atEntry {hist : History} {p a b entry : hist.Place} {v : Frame.Run.Visit}
    {prev : Option Frame.Run.Node} {n m : Frame.Run.Node} (h : LocatedSegment hist p a b entry v prev n m)
    (hnone : prev = none) : a = entry := by
  subst prev
  obtain ⟨ha⟩ := h.startSite
  exact ha

/-- An index segment placed at the given history bounds produces the node segment and its
world and hash identities. -/
theorem segLink_of_indices {hist : History} {p a b entry : hist.Place}
    {v : Frame.Run.Visit} {i k d : Nat} {n m : Frame.Run.Node}
    (hentry : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hruns : RunsAs manager v.node.start.context = true)
    (hn : (Frame.Run.spine v.node.run)[i]? = some n)
    (hm : (Frame.Run.spine v.node.run)[k]? = some m)
    (hi : SegStart (Frame.Run.spine v.node.run) i)
    (hk : SegEnd (Frame.Run.spine v.node.run) i k)
    (hoff : (spinePos v.node.run)[i]? = some d)
    (ha : a.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i)
    (hb : b.val = entry.val + d + (k - i))
    (hpa : p ≤ a) (hab : a < b) (hhash : visitHash manager (hist.pt a) = none) :
    ∃ prev, SegStartDone v.node prev n ∧ SegEndN n m ∧ SegLink hist p a b n m := by
  obtain ⟨a', b', d', hoff', _, ha', hb', _, hwA, hwB, _, _, hspan⟩ :=
    segment_bridge hist entry v hentry hstart i k hi hk
  have hd : d = d' := Option.some.inj (hoff.symm.trans hoff')
  have heqA : a = a' := Fin.ext (ha.trans ha'.symm)
  have heqB : b = b' := Fin.ext (hb.trans (by rw [hd, hb']))
  subst a'
  subst b'
  obtain ⟨prev, hsegStart, _, hsegEnd, hpre, hworldA, hworldB, _⟩ :=
    segment_nodes v.node i k n m hn hm hi hk
  have hspan' := hspan manager
  rw [hruns, ite_eq_left rfl, ← hpre] at hspan'
  have hlink : SegLink hist p a b n m :=
    ⟨le_of_lt hab, (spanPre_append_at hpa hab hhash).trans (by rw [hspan']),
      hwA.trans hworldA.symm, hwB.trans hworldB.symm⟩
  rcases segStartDone_of_segStartAt hsegStart with h | ⟨_, _, h⟩
  · exact ⟨prev, h, hsegEnd, hlink⟩
  · exact ⟨some n, h, hsegEnd, hlink⟩

/-! ## Identifying the next boundary from a located start -/

/-- The visit and node readers agree on whether the step spawns a child. -/
theorem spawn_flag (v : Frame.Run.Visit) : (spawnOf v).isSome = IsCallNode v.node := by
  unfold spawnOf IsCallNode
  cases v.node.head <;> rfl

/-- A named finishing visit is a finishing node. -/
theorem finish_flag (v : Frame.Run.Visit) :
    FinishedHalt v ↔ IsFinishNode v.node = true := by
  unfold FinishedHalt IsFinishNode
  cases v.node.head with
  | halt out =>
    cases out with
    | error => exact ⟨False.elim, fun h => by cases h⟩
    | ok out =>
      cases out with
      | finished => exact ⟨fun _ => rfl, fun _ => trivial⟩
      | reverted | halted => exact ⟨False.elim, fun h => by cases h⟩
  | next | callDone | callRan | callDoneEnd | callRanEnd =>
    exact ⟨False.elim, fun h => by cases h⟩

private theorem segmentStartOff_le {sp : List Frame.Run.Node} {P : List Nat} {i d : Nat}
    (hd : P[i]? = some d) : segStartOff sp P i ≤ d := by
  unfold segStartOff
  rw [hd, Option.getD_some]
  split
  · exact Nat.sub_le _ _
  · rfl

private theorem startOff_zero {sp : List Frame.Run.Node} {P : List Nat} {d : Nat}
    (hd : P[0]? = some d) : segStartOff sp P 0 = d := by
  unfold segStartOff
  rw [ite_eq_right (fun h => Nat.lt_irrefl 0 h.1), hd, Option.getD_some]

/-- Every place strictly inside a spine segment is the visit of a non-entry node of that frame.
The last equation locates the visit relative to the first node of the segment. -/
theorem segment_interior_visit {hist : History} {entry j : hist.Place} {v : Frame.Run.Visit}
    {i k d : Nat} (he : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hi : SegStart (Frame.Run.spine v.node.run) i) (hk : SegEnd (Frame.Run.spine v.node.run) i k)
    (hd : (spinePos v.node.run)[i]? = some d)
    (hlo : entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i < j.val)
    (hhi : j.val < entry.val + d + (k - i)) :
    ∃ l node, i ≤ l ∧ l < k ∧ l ≠ 0 ∧ (Frame.Run.spine v.node.run)[l]? = some node ∧
      (hist.pt j).visit = some (spineVisit node v.path v.kept true v.enclosing l) ∧
      entry.val + d + (l - i) = j.val := by
  obtain ⟨_, _, offset, ho, _, _, _, _, _, _, visits, _, _⟩ :=
    segment_bridge hist entry v he hstart i k hi hk
  have hdeq := Option.some.inj (ho.symm.trans hd)
  subst offset
  have hfloor : entry.val + d ≤ j.val := by
    unfold segStartOff at hlo
    rw [hd, Option.getD_some] at hlo
    split at hlo <;> omega
  let l := i + (j.val - (entry.val + d))
  have hil : i ≤ l := by dsimp only [l]; omega
  have hlk : l < k := by have hik := hk.1; dsimp only [l]; omega
  obtain ⟨last, hlast, _⟩ := hk.2.1
  have hl := Nat.lt_trans hlk (List.getElem?_eq_some_iff.mp hlast).1
  let node := (Frame.Run.spine v.node.run)[l]
  have hn : (Frame.Run.spine v.node.run)[l]? = some node := List.getElem?_eq_getElem hl
  obtain ⟨pt, atInterior, hv, _⟩ := visits l node hil (Nat.le_of_lt hlk) hn
  have hpos : entry.val + d + (l - i) = j.val := by dsimp only [l]; omega
  rw [hpos, getElem?_pt hist j, Option.some.injEq] at atInterior
  refine ⟨l, node, hil, hlk, ?_, hn, atInterior ▸ hv, hpos⟩
  intro hz
  have iz : i = 0 := by omega
  subst i
  rw [startOff_zero hd] at hlo
  rw [hz, Nat.sub_zero, Nat.add_zero] at hpos
  omega

/-- From a located manager segment start, the first call or finish on its spine is the next
boundary of the history. For a resumption the start place is before its first node; otherwise the
start node is either quiet or a call that finishes at entry. -/
theorem segLink_of_nextBoundary {hist : History} {p a b entry : hist.Place}
    {v : Frame.Run.Visit} {i d : Nat} {n : Frame.Run.Node}
    (hentry : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hkept : (hist.pt entry).kept = true)
    (hruns : RunsAs manager v.node.start.context = true) (hfinished : Frame.rawFinished v.node.exit = true)
    (hn : (Frame.Run.spine v.node.run)[i]? = some n)
    (hi : SegStart (Frame.Run.spine v.node.run) i)
    (hoff : (spinePos v.node.run)[i]? = some d)
    (ha : a.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i)
    (hadvances : a.val < entry.val + d ∨ IsDoneCall n = true ∨ (IsCallNode n || IsFinishNode n) = false)
    (hdoneAt : IsDoneCall n = true → a.val = entry.val + d)
    (hpa : p ≤ a) (hnext : NextBoundary hist p a b)
    (hhash : visitHash manager (hist.pt a) = none) :
    ∃ k m prev, SegmentSpineAt hist entry a b v i k d n m ∧
      SegStartDone v.node prev n ∧ SegEndN n m ∧ SegLink hist p a b n m := by
  obtain ⟨k, hend⟩ := exists_segEnd hn hfinished
  obtain ⟨m, hm, hmNamed, hmDone⟩ := hend.2.1
  obtain ⟨a', b', d', hd', hendPos, ha', hb', _, _, _, _, _, _⟩ :=
    segment_bridge hist entry v hentry hstart i k hi hend
  have hdeq : d' = d := Option.some.inj (hd'.symm.trans hoff)
  subst d'
  have hpav : p.val ≤ a.val := hpa
  have hstartLe : a.val ≤ entry.val + d := by rw [ha]; exact Nat.add_le_add_left (segmentStartOff_le hoff) _
  have hbgt : a < b' := by
    change a.val < b'.val
    rw [hb']
    rcases hadvances with first | done | quiet
    · omega
    · by_cases hki : k = i
      · subst k
        rw [hn, Option.some.injEq] at hm
        subst m
        rw [hmDone rfl] at done
        cases done
      · have hik := hend.1
        omega
    · by_cases hki : k = i
      · subst k
        rw [hn, Option.some.injEq] at hm
        subst m
        rw [hmNamed] at quiet
        cases quiet
      · have hik := hend.1
        omega
  obtain ⟨len, placed, _⟩ := spine_bridge hist entry.val (hist.pt entry) v
    (getElem?_pt hist entry) hentry hstart
  obtain ⟨point, atEnd, endVisit, _, frame, _, keptEnd, _, _, _⟩ :=
    placed k m (d + (k - i)) hm hendPos
  rw [← Nat.add_assoc, ← hb', getElem?_pt hist b', Option.some.injEq] at atEnd
  have isBoundary : Boundary hist p b' := by
    right
    left
    refine ⟨atEnd ▸ keptEnd.trans hkept, ?_⟩
    unfold Named
    rw [atEnd, frame]
    refine Or.inr (Or.inr ⟨_, endVisit, Or.inr ?_⟩)
    rw [spawn_flag, finish_flag]
    exact Bool.or_eq_true_iff.mp hmNamed
  have noBoundary : ∀ j : hist.Place, a < j → j < b' → ¬ Boundary hist p j := by
    intro j haj hjb
    have hajv : a.val < j.val := haj
    have hjbv : j.val < b'.val := hjb
    obtain ⟨l, node, hil, hlk, lne, hnode, innerAt, hjPos⟩ :=
      segment_interior_visit hentry hstart hi hend hoff (ha ▸ hajv) (hb' ▸ hjbv)
    let inner := spineVisit node v.path v.kept true v.enclosing l
    have hquiet : (IsCallNode node || IsFinishNode node) = false := by
      rcases hend.2.2 l node hil hlk hnode with quiet | ⟨hidx, hd⟩
      · exact quiet
      · rw [hidx, hn, Option.some.injEq] at hnode
        have done : IsDoneCall n = true := by rw [hnode]; exact hd
        have := hdoneAt done
        rw [hidx, Nat.sub_self, Nat.add_zero] at hjPos
        omega
    have hfs : inner.frameStart = false := by simp only [inner, spineVisit, ite_eq_right lne]
    obtain ⟨hfr, _, hcl, _⟩ := visit_frame hist j.val (hist.pt j) inner (getElem?_pt hist j) innerAt
    have hctx : inner.node.start.context = v.node.start.context :=
      spine_context v.node.run node (List.mem_of_getElem? hnode)
    have notNamed : ¬ Named hist j := by
      unfold Named
      rw [hfr, hctx]
      dsimp only
      rw [hruns, hcl]
      rintro (h | h | ⟨w, wAt, hfs' | hcall | hfinish⟩)
      · cases h
      · cases h
      all_goals
        have eq := Option.some.inj (wAt.symm.trans innerAt)
        subst w
      · rw [hfs] at hfs'
        cases hfs'
      · rw [spawn_flag] at hcall
        change IsCallNode node = true at hcall
        rw [(Bool.or_eq_false_iff.mp hquiet).1] at hcall
        cases hcall
      · have hs : IsFinishNode node = true := (finish_flag inner).mp hfinish
        rw [(Bool.or_eq_false_iff.mp hquiet).2] at hs
        cases hs
    rintro (equal | ⟨_, named⟩ | observed)
    · have := congrArg Fin.val equal
      omega
    · exact notNamed named
    · exact not_observed_of_nonentry innerAt hfs observed
  have equal : b = b' := by
    rcases lt_trichotomy b b' with hlt | eq | hgt
    · exact False.elim (noBoundary b hnext.1 hlt hnext.2.1)
    · exact eq
    · exact False.elim (hnext.2.2 b' hbgt hgt isBoundary)
  subst b'
  obtain ⟨prev, start, stop, hlink⟩ :=
    segLink_of_indices hentry hstart hruns hn hm hi hend hoff ha hb' hpa hnext.1 hhash
  exact ⟨k, m, prev, ⟨hn, hm, hi, hend, hoff, ha, hb', hdoneAt⟩, start, stop, hlink⟩

private theorem call_flag_of_done {n : Frame.Run.Node} (h : IsDoneCall n = true) :
    IsCallNode n = true := by
  unfold IsDoneCall at h
  split at h
  · rename_i hh
    unfold IsCallNode
    rw [hh]
    rfl
  · cases h

/-- Starting at a kept return, the deployed manager's restriction on consecutive calls puts
the resumed node on the segment beginning at the return, with the return's exact world. -/
theorem segLink_from_return {hist : History} {p a b : hist.Place}
    (hroot : ManagerRooted hist p) (hpa : p ≤ a) (hnext : NextBoundary hist p a b)
    (hclose : (hist.pt a).closes = true) (hkept : (hist.pt a).kept = true)
    (hruns : ∃ ctx, (hist.pt a).frame = some ctx ∧ RunsAs manager ctx = true)
    (managerFrame : ∀ (entryAt : hist.Place) (entry : Frame.Run.Visit),
      p ≤ entryAt → (hist.pt entryAt).visit = some entry → entry.frameStart = true →
      (hist.pt entryAt).kept = true → RunsAs manager entry.node.start.context = true →
      ManagerFrame entry.node ∧ Frame.rawFinished entry.node.exit = true)
    (resumeNotCall : ManagerResumeNotCallStatement) :
    ∃ (entryAt : hist.Place) (entry : Frame.Run.Visit) (prev n m : Frame.Run.Node),
      LocatedSegment hist p a b entryAt entry (some prev) n m := by
  have hsucc : a.val + 1 < hist.points.length :=
    Nat.lt_of_le_of_lt hnext.1 b.isLt
  obtain ⟨entryAt, entry, i, d, prev, n, he, hs, hk, hipos, hp, hran, hn, hsuccNode, hd, hpos, ha,
    _, hf, path, callAt, call, entryBefore, callBefore, callVisit, callNode, callPath, inside⟩ :=
    return_on_spine hist a hsucc hclose hkept
  obtain ⟨ctx, hctx, hr⟩ := hruns
  rw [hf, Option.some.injEq] at hctx
  have hr' : RunsAs manager entry.node.start.context = true := by rw [hctx]; exact hr
  have hafter : p.val ≤ entryAt.val + d := by
    have h := hpa
    change p.val ≤ a.val at h
    omega
  have hbound := entry_le_of_quiet hroot.2 (beq_iff_eq.mp hr') he hs hn hd hafter
  obtain ⟨hmf, hfin⟩ := managerFrame entryAt entry hbound he hs hk hr'
  have mem := List.mem_of_getElem? hp
  have hnc := resumeNotCall entry.node hmf prev mem (isRanCall_isCallNode hran).1 n hsuccNode
  have hnDone : IsDoneCall n = false := Bool.eq_false_iff.mpr fun h => by
    rw [call_flag_of_done h] at hnc
    cases hnc
  have hstart : SegStart (Frame.Run.spine entry.node.run) i := Or.inr (Or.inl ⟨prev, hipos, hp, hran⟩)
  have hnoHash : visitHash manager (hist.pt a) = none := by
    unfold visitHash
    rw [(exit_point_shape hist a.val (hist.pt a) (getElem?_pt hist a) hclose).2]
  obtain ⟨k, m, _, placed, _, hend, hlink⟩ :=
    segLink_of_nextBoundary he hs hk hr' hfin hn hstart hd ha (.inl (by omega))
      (fun h => by rw [hnDone] at h; cases h) hpa hnext hnoHash
  have startSite : SegmentStartSite hist p a entryAt (some prev) := by
    rw [← callNode]
    exact SegmentStartSite.returned (le_trans hbound entryBefore) callBefore callVisit hclose
      (by rw [callPath]; exact path) inside
  exact ⟨entryAt, entry, prev, n, m, hbound, he, hs, hk, hr', ⟨i, k, d, placed⟩,
    Or.inr (Or.inl ⟨prev, rfl, mem, hran, hsuccNode⟩), startSite, hend, hlink⟩

/-- The segment from a manager's actual entry begins at its first node. -/
theorem segLink_from_entry {hist : History} {p a b : hist.Place} {v : Frame.Run.Visit}
    (hpa : p ≤ a) (hnext : NextBoundary hist p a b)
    (hv : (hist.pt a).visit = some v) (hvs : v.frameStart = true) (hkept : (hist.pt a).kept = true)
    (hframe : ManagerFrame v.node) (hfin : Frame.rawFinished v.node.exit = true)
    (hnoCall : ManagerEntryNotCallStatement)
    (hnoFinish : IsFinishNode v.node = false) :
    ∃ m, LocatedSegment hist p a b a v none v.node m := by
  have hquiet : (IsCallNode v.node || IsFinishNode v.node) = false := by
    rw [hnoCall v.node hframe, hnoFinish]
    rfl
  have hd := spinePos_zero v.node.run
  have hloc : a.val = a.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) 0 := by
    rw [startOff_zero hd, Nat.add_zero]
  have hnoHash : visitHash manager (hist.pt a) = none := by
    unfold visitHash hashedAt?
    rw [hv]
    dsimp only
    rw [hframe.runsAs, ite_eq_left rfl, hframe.entered.stack]
    split <;> first | rfl | contradiction
  obtain ⟨k, m, _, placed, _, hend, hlink⟩ :=
    segLink_of_nextBoundary hv hvs hkept hframe.runsAs hfin (spine_zero v.node.run)
      (Or.inl rfl) hd hloc (.inr (.inr hquiet)) (fun _ => (Nat.add_zero _).symm) hpa hnext hnoHash
  exact ⟨m, hpa, hv, hvs, hkept, hframe.runsAs, ⟨0, k, 0, placed⟩, segStartDone_entry v.node,
    SegmentStartSite.entry rfl, hend, hlink⟩

/-- The segment starting at a call that finishes at entry resumes from that very call. The
manager's non-consecutive-call fact excludes interpreting this site as an earlier call's return. -/
theorem segLink_from_callDone {hist : History} {p a b : hist.Place} {v : Frame.Run.Visit}
    (hroot : ManagerRooted hist p) (hpa : p ≤ a) (hnext : NextBoundary hist p a b)
    (hv : (hist.pt a).visit = some v) (hkept : (hist.pt a).kept = true)
    (hruns : RunsAs manager v.node.start.context = true) (hcall : IsDoneCall v.node = true)
    (managerFrame : ∀ (entryAt : hist.Place) (entry : Frame.Run.Visit),
      p ≤ entryAt → (hist.pt entryAt).visit = some entry → entry.frameStart = true →
      (hist.pt entryAt).kept = true → RunsAs manager entry.node.start.context = true →
      ManagerFrame entry.node ∧ Frame.rawFinished entry.node.exit = true)
    (resumeNotCall : ManagerResumeNotCallStatement) :
    ∃ (entryAt : hist.Place) (entry : Frame.Run.Visit) (m : Frame.Run.Node),
      LocatedSegment hist p a b entryAt entry (some v.node) v.node m := by
  obtain ⟨entryAt, entry, d, hloc, he, hs, i, hn, hd, _⟩ := visit_on_spine hist a v hv
  obtain ⟨_, placed, _⟩ := spine_bridge hist entryAt.val (hist.pt entryAt) entry
    (getElem?_pt hist entryAt) he hs
  obtain ⟨pt, hpt, _, _, _, _, hptKept, _, _, _⟩ := placed i v.node d hn hd
  rw [hloc, getElem?_pt hist a, Option.some.injEq] at hpt
  have hk : (hist.pt entryAt).kept = true := hptKept.symm.trans (hpt ▸ hkept)
  have hctx := spine_context entry.node.run v.node (List.mem_of_getElem? hn)
  have hr : RunsAs manager entry.node.start.context = true := hctx ▸ hruns
  have hafter : p.val ≤ entryAt.val + d := by rw [hloc]; exact hpa
  have hbound := entry_le_of_quiet hroot.2 (beq_iff_eq.mp hr) he hs hn hd hafter
  obtain ⟨hmf, hfin⟩ := managerFrame entryAt entry hbound he hs hk hr
  have hcallFlag := call_flag_of_done hcall
  have hreturn : ¬ (0 < i ∧ ((Frame.Run.spine entry.node.run)[i - 1]?.map IsRanCall) = some true) := by
    rintro ⟨hi, hc⟩
    obtain ⟨prev, hp, hran⟩ := Option.map_eq_some_iff.mp hc
    have hnp : (Frame.Run.spine entry.node.run)[i - 1 + 1]? = some v.node := by
      rw [Nat.sub_add_cancel hi]
      exact hn
    have hparent := spine_next entry.node.run (i - 1) prev v.node hp hnp
    have hnc := resumeNotCall entry.node hmf prev (List.mem_of_getElem? hp)
      (isRanCall_isCallNode hran).1 v.node hparent
    rw [hcallFlag] at hnc
    cases hnc
  have hloc' : a.val = entryAt.val + segStartOff (Frame.Run.spine entry.node.run) (spinePos entry.node.run) i := by
    unfold segStartOff
    rw [ite_eq_right hreturn, hd, Option.getD_some]
    exact hloc.symm
  have hnoHash : visitHash manager (hist.pt a) = none := by
    obtain ⟨op, hop⟩ := Blanc.Lift.isCallNode_getOp hcallFlag
    unfold visitHash hashedAt?
    rw [hv]
    dsimp only
    rw [hruns, ite_eq_left rfl, Frame.Running.getOp, hop]
  obtain ⟨k, m, _, placed, _, hend, hlink⟩ :=
    segLink_of_nextBoundary he hs hk hr hfin hn (.inr (.inr ⟨v.node, hn, hcall⟩))
      hd hloc' (.inr (.inl hcall)) (fun _ => hloc.symm) hpa hnext hnoHash
  exact ⟨entryAt, entry, m, hbound, he, hs, hk, hr, ⟨i, k, d, placed⟩,
    Or.inr (Or.inr ⟨rfl, List.mem_of_getElem? hn, hcall⟩), SegmentStartSite.done hv hcall, hend, hlink⟩

end Blanc.V4.Proof
