import Blanc.Chain.SegmentBridgeCover
import Blanc.Uniswap.V4.Proof.SegmentLink
import Blanc.Uniswap.V4.Proof.SolvencyStepOther

/-! Completeness of the segment starts for consecutive kept PoolManager boundaries. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem boundary_of_noFrameOrReturn {hist : History} {p j : hist.Place}
    (hkept : (hist.pt j).kept = true) (h : (hist.pt j).frame = none ∨ (hist.pt j).closes = true) :
    Boundary hist p j := by
  refine Or.inr (Or.inl ⟨hkept, ?_⟩)
  unfold Named
  rcases h with hn | hc
  · rw [hn]
    trivial
  · split
    · trivial
    · exact Or.inr (Or.inl hc)

private theorem call_site_not_segment {hist : History} {p a b : hist.Place} {v : Frame.Run.Visit}
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (hv : (hist.pt a).visit = some v) (head : v.node.head = .callRan f cr raw pc s)
    (hk : (hist.pt a).kept = true) (hnext : NextBoundary hist p a b)
    (hres : (hist.pt b).restored = false) (pathSame : (hist.pt b).path = (hist.pt a).path) : False := by
  obtain ⟨ret, ha, hcl, hnone, hkept, hret, inside⟩ := history_ran_return hv head hk
  have pathA := (visit_frame hist a.val (hist.pt a) v (getElem?_pt hist a) hv).2.1
  rcases lt_trichotomy b ret with before | eq | after
  · obtain ⟨path, hp, deep⟩ := inside b hnext.1 before
    rw [pathSame, pathA, Option.some.injEq] at hp
    rw [← hp] at deep
    exact Nat.lt_irrefl _ deep
  · subst ret
    have commits : Frame.settlementCommits f raw = true := by
      cases eq : Frame.settlementCommits f raw with
      | true => rfl
      | false => rw [hres, eq] at hret; cases hret
    obtain ⟨child, w, childAt, childVisit, _, _, observed⟩ := history_child_entry hv head hk
    have hlt : a < child := by change a.val < child.val; omega
    have childLe : child ≤ b := by
      have hab : a.val < b.val := ha
      change child.val ≤ b.val
      omega
    rcases eq_or_lt_of_le childLe with same | earlier
    · subst child
      rw [hnone] at childVisit
      cases childVisit
    · exact hnext.2.2 child hlt earlier (Or.inr (Or.inr (observed commits)))
  · exact hnext.2.2 ret ha after (boundary_of_noFrameOrReturn hkept (Or.inr hcl))

private theorem finish_site_not_segment {hist : History} {p a b : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt a).visit = some v) (hf : IsFinishNode v.node = true)
    (hk : (hist.pt a).kept = true) (hnext : NextBoundary hist p a b)
    (bInFrame : (hist.pt b).frame ≠ none) (pathSame : (hist.pt b).path = (hist.pt a).path) : False := by
  obtain ⟨j, whereJ, keptJ, shape⟩ := history_finish_successor hv hf hk
  have hj : a < j := by change a.val < j.val; omega
  have hjb : j ≤ b := by
    have hab : a.val < b.val := hnext.1
    change j.val ≤ b.val
    omega
  rcases eq_or_lt_of_le hjb with same | before
  · subst j
    rcases shape with outside | ⟨_, path, hp, shallow⟩
    · exact bInFrame outside
    · have pathA := (visit_frame hist a.val (hist.pt a) v (getElem?_pt hist a) hv).2.1
      rw [pathSame, pathA, Option.some.injEq] at hp
      rw [← hp] at shallow
      exact Nat.lt_irrefl _ shallow
  · exact hnext.2.2 j hj before
      (boundary_of_noFrameOrReturn keptJ (shape.elim Or.inl fun h => Or.inr h.1))

private theorem finish_of_finishedHalt {v : Frame.Run.Visit} (h : FinishedHalt v) :
    IsFinishNode v.node = true := by
  unfold FinishedHalt at h
  split at h
  · rename_i hhead
    unfold IsFinishNode
    rw [hhead]
  · cases h

/-- At a non-restored next boundary in the same manager frame, the left boundary is an
entry, a return, or a call that finished at entry. A committed child contributes its
own observed entry before returning. An uncommitted child returns by restoration. -/
theorem segment_start_of_same_manager {hist : History} {p a b : hist.Place}
    (rooted : ManagerRooted hist p) (hbound : Boundary hist p a)
    (hnext : NextBoundary hist p a b) (hres : (hist.pt b).restored = false)
    (same : SameManagerFrame hist a b) :
    (hist.pt a).closes = true ∨
      ∃ v, (hist.pt a).visit = some v ∧ (v.frameStart = true ∨ IsDoneCall v.node = true) := by
  obtain ⟨ctx, hframe, hrun, hframeB, pathSame⟩ := same
  have hk := boundary_kept rooted hbound
  cases hc : (hist.pt a).closes with
  | true => exact Or.inl rfl
  | false =>
    obtain ⟨v, hv⟩ := (point_shape hist a).frameVisit ctx hframe hc
    cases hs : v.frameStart with
    | true => exact Or.inr ⟨v, hv, Or.inl hs⟩
    | false =>
      have hkind : (spawnOf v).isSome = true ∨ FinishedHalt v := by
        rcases hbound with eq | ⟨_, named⟩ | observed
        · have hframes := visit_point hist a.val (hist.pt a) v (getElem?_pt hist a) hv
          have hctx := (point_shape hist a).visitFrame v hv
          have contextEq := Option.some.inj (hctx.symm.trans hframe)
          have mem : ctx ∈ (hist.pt a).openFrames := by
            rw [hframes, contextEq]
            exact List.mem_cons_self
          rw [eq] at mem
          exact False.elim (rooted.2.2.1 ctx mem (beq_iff_eq.mp hrun))
        · unfold Named at named
          rw [hframe] at named
          dsimp only at named
          rw [hrun, hc] at named
          rcases named with impossible | impossible | ⟨v', hv', flags⟩
          · cases impossible
          · cases impossible
          · have eq := Option.some.inj (hv'.symm.trans hv)
            subst v'
            rcases flags with start | other
            · rw [hs] at start
              cases start
            · exact other
        · rcases observed with tip | ⟨v', hv', start, _, _⟩
          · rw [visit_not_tip hv] at tip
            cases tip
          · have eq := Option.some.inj (hv'.symm.trans hv)
            subst v'
            rw [hs] at start
            cases start
      rcases hkind with spawn | finishes
      · cases head : v.node.head with
        | halt | next =>
          simp only [spawnOf, head, Option.isSome_none, Bool.false_eq_true] at spawn
        | callDone =>
          refine Or.inr ⟨v, hv, Or.inr ?_⟩
          unfold IsDoneCall
          rw [head]
        | callRan =>
          exact False.elim (call_site_not_segment hv head hk hnext hres pathSame)
        | callDoneEnd | callRanEnd =>
          have notEnds := kept_not_endsOnCall hist a hv hk
          unfold EndsOnCall at notEnds
          rw [head] at notEnds
          cases notEnds
      · exact False.elim (finish_site_not_segment hv (finish_of_finishedHalt finishes) hk hnext
          (by rw [hframeB]; exact Option.some_ne_none _) pathSame)

/-- Every non-restored transition between consecutive boundaries in the same manager frame
has the node segment and world and prefix identities required by the solvency step. -/
theorem segLink_of_same_manager {hist : History} {p a b : hist.Place}
    (rooted : ManagerRooted hist p) (hpa : p ≤ a) (hbound : Boundary hist p a)
    (hnext : NextBoundary hist p a b) (hres : (hist.pt b).restored = false)
    (same : SameManagerFrame hist a b)
    (managerFrames : ManagerFramesStatement)
    (entryNotCall : ManagerEntryNotCallStatement)
    (resumeNotCall : ManagerResumeNotCallStatement) :
    ∃ (j : hist.Place) (v : Frame.Run.Visit) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node),
      p ≤ j ∧ (hist.pt j).visit = some v ∧ v.frameStart = true ∧
      SegStartDone v.node prev n ∧ SegEndN n m ∧ SegLink hist p a b n m := by
  have keptA := boundary_kept rooted hbound
  have casesA := segment_start_of_same_manager rooted hbound hnext hres same
  obtain ⟨ctx, hframe, hrun, hframeB, pathSame⟩ := same
  have managerFrame (j : hist.Place) (v : Frame.Run.Visit) (hp : p ≤ j)
      (hv : (hist.pt j).visit = some v) (hs : v.frameStart = true) (hk : (hist.pt j).kept = true)
      (hr : RunsAs manager v.node.start.context = true) :
      ManagerFrame v.node ∧ Frame.rawFinished v.node.exit = true :=
    ⟨managerFrames hist p j v rooted hp hv hs hr, history_kept_visit_finishes hv hk⟩
  rcases casesA with close | ⟨v, hv, entry | done⟩
  · obtain ⟨j, v, _, _, prev, n, m, hp, hv, hvs, _, _, _, hstart, hend, hlink⟩ :=
      segLink_from_return rooted hpa hnext close keptA ⟨ctx, hframe, hrun⟩ managerFrame resumeNotCall
    exact ⟨j, v, some prev, n, m, hp, hv, hvs, hstart, hend, hlink⟩
  · have contextEq := Option.some.inj (((point_shape hist a).visitFrame v hv).symm.trans hframe)
    have hrunV : RunsAs manager v.node.start.context = true := by rw [contextEq]; exact hrun
    obtain ⟨hframeV, finished⟩ := managerFrame a v hpa hv entry keptA hrunV
    have notFinish : IsFinishNode v.node = false := Bool.eq_false_iff.mpr fun fin =>
      finish_site_not_segment hv fin keptA hnext
        (by rw [hframeB]; exact Option.some_ne_none _) pathSame
    obtain ⟨_, m, _, hstart, hend, hlink⟩ :=
      segLink_from_entry hpa hnext hv entry keptA hframeV finished entryNotCall notFinish
    exact ⟨a, v, none, v.node, m, hpa, hv, entry, hstart, hend, hlink⟩
  · have contextEq := Option.some.inj (((point_shape hist a).visitFrame v hv).symm.trans hframe)
    have hrunV : RunsAs manager v.node.start.context = true := by rw [contextEq]; exact hrun
    obtain ⟨j, w, _, _, m, hp, hw, hws, _, _, hstart, hend, hlink⟩ :=
      segLink_from_callDone rooted hpa hnext hv keptA hrunV done managerFrame resumeNotCall
    exact ⟨j, w, some v.node, v.node, m, hp, hw, hws, hstart, hend, hlink⟩

end Blanc.V4.Proof
