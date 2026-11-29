import Blanc.Uniswap.V4.Proof.FeeHopReduction
import Blanc.Uniswap.V4.Proof.SolvencyStepAssembly
import Blanc.Uniswap.V4.Proof.SolvencyUndo
import Blanc.Lift.UniswapV4.PoolManager.WalkCore

/-! The ordinary history boundaries are exactly the kept places outside strict manager segments. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-- The visit and node readers agree on whether the step spawns a child. -/
theorem spawn_flag (v : Frame.Run.Visit) : (spawnOf v).isSome = IsCallNode v.node := by
  unfold spawnOf IsCallNode
  cases v.node.head <;> rfl

/-- A named finishing visit is a finishing node. -/
theorem finish_flag (v : Frame.Run.Visit) : FinishedHalt v ↔ IsFinishNode v.node = true := by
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

private theorem done_is_call {n : Frame.Run.Node} (hd : IsDoneCall n = true) : IsCallNode n = true := by
  rcases n with ⟨r, o, t⟩
  cases t <;> first | rfl | cases hd

private theorem manager_spine_named_inside {hist : History} {entry j : hist.Place} {v : Frame.Run.Visit}
    {i k d : Nat}
    (hmanager : ManagerFrame v.node) (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true)
    (hi : SegStart (Frame.Run.spine v.node.run) i) (hk : SegEnd (Frame.Run.spine v.node.run) i k)
    (hd : (spinePos v.node.run)[i]? = some d)
    (hlo : entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i < j.val)
    (hhi : j.val < entry.val + d + (k - i)) : ¬ Named hist j := by
  obtain ⟨l, n, hil, hlk, hlne, hnode, hvisit, hpos⟩ := segment_interior_visit hv hs hi hk hd hlo hhi
  have hquiet : (IsCallNode n || IsFinishNode n) = false := by
    rcases hk.2.2 l n hil hlk hnode with h | ⟨rfl, hdone⟩
    · exact h
    · have hbefore : segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) l < d := by
        rw [Nat.sub_self, Nat.add_zero] at hpos
        omega
      unfold segStartOff at hbefore
      rw [hd, Option.getD_some] at hbefore
      split at hbefore
      · rename_i hr
        obtain ⟨prev, hp, hran⟩ := Option.map_eq_some_iff.mp hr.2
        have hn' : (Frame.Run.spine v.node.run)[l - 1 + 1]? = some n := by
          rw [show l - 1 + 1 = l by have := hr.1; omega]
          exact hnode
        have hsucc := spine_next v.node.run (l - 1) prev n hp hn'
        have noCall := Blanc.Lift.UniswapV4.PoolManager.managerFrame_resume_not_call
          hmanager prev (List.mem_of_getElem? hp) (isRanCall_isCallNode hran).1 n hsucc
        rw [done_is_call hdone] at noCall
        cases noCall
      · exact (Nat.lt_irrefl _ hbefore).elim
  let w := spineVisit n v.path v.kept true v.enclosing l
  have hwstart : w.frameStart = false := by simp only [w, spineVisit, ite_eq_right hlne]
  have hnctx : n.start.context = v.node.start.context :=
    spine_context v.node.run n (List.mem_of_getElem? hnode)
  have hctx : (hist.pt j).frame = some v.node.start.context := by
    rw [(point_shape hist j).visitFrame w hvisit]
    exact congrArg some hnctx
  unfold Named
  rw [hctx]
  change ¬ (RunsAs manager v.node.start.context = false ∨ (hist.pt j).closes = true ∨
    ∃ w', (hist.pt j).visit = some w' ∧ (w'.frameStart = true ∨ (spawnOf w').isSome = true ∨ FinishedHalt w'))
  rw [hmanager.runsAs, (point_shape hist j).visitCloses w hvisit]
  rintro (h | h | ⟨w', hw', hfs | hsp | hfin⟩)
  · cases h
  · cases h
  all_goals
    have eq : w' = w := Option.some.inj (hw'.symm.trans hvisit)
    subst w'
  · rw [hwstart] at hfs
    cases hfs
  · rw [spawn_flag] at hsp
    exact Bool.false_ne_true ((Bool.or_eq_false_iff.mp hquiet).1.symm.trans hsp)
  · exact Bool.false_ne_true ((Bool.or_eq_false_iff.mp hquiet).2.symm.trans ((finish_flag w).mp hfin))

/-- An ordinary solvency boundary lies outside every strict manager segment relevant to fees. -/
theorem ordinary_boundary_outside {hist : History} {p j : hist.Place}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hbd : Boundary hist p j) :
    ¬ InManagerSegment hist p j.val := by
  rcases hbd with rfl | ⟨_, hnamed⟩ | hobs
  · rintro ⟨entry, v, hpe, hv, hs, hk, hc, hruns, i, k, d, hi, hend, hpos, hlo, hhi⟩
    omega
  · rintro ⟨entry, v, hpe, hv, hs, hk, hc, hruns, i, k, d, hi, hend, hpos, hlo, hhi⟩
    obtain ⟨_, _, d₀, hd₀, hendPos, _⟩ := segment_bridge hist entry v hv hs i k hi hend
    rw [hendPos, Option.some.injEq] at hpos
    rw [← hpos, ← Nat.add_assoc] at hhi
    obtain ⟨hm, _, _⟩ := hyps.frames hist p entry.val v hr
      ⟨hpe, hist.pt entry, getElem?_pt hist entry, hv, hs, hk, hc, hruns⟩
    exact manager_spine_named_inside hm hv hs hi hend hd₀ hlo hhi hnamed
  · exact observed_outside_segment hobs

private theorem continuing_kind {n n' : Frame.Run.Node} (h : n.parentNext = some n') :
    (IsCallNode n || IsFinishNode n) = false ∨ IsRanCall n = true ∨ IsDoneCall n = true := by
  rcases n with ⟨r, o, t⟩
  cases t with
  | next => exact .inl rfl
  | callRan => exact .inr (.inl rfl)
  | callDone => exact .inr (.inr rfl)
  | halt | callDoneEnd | callRanEnd => cases h

private theorem quiet_spine_segment {F n : Frame.Run.Node} {l : Nat}
    (hn : (Frame.Run.spine F.run)[l]? = some n) (hf : Frame.rawFinished F.exit = true)
    (hq : (IsCallNode n || IsFinishNode n) = false) :
    ∃ i k, i ≤ l ∧ l < k ∧ SegStart (Frame.Run.spine F.run) i ∧ SegEnd (Frame.Run.spine F.run) i k := by
  let sp := Frame.Run.spine F.run
  let i := Nat.findGreatest (SegStart sp) l
  have hil : i ≤ l := Nat.findGreatest_le _
  have hi : SegStart sp i :=
    Nat.findGreatest_spec (m := 0) (Nat.zero_le l) (Or.inl rfl)
  have notStart {j : Nat} (hij : i < j) (hjl : j ≤ l) : ¬ SegStart sp j := fun hj =>
    (Nat.not_lt_of_ge (Nat.le_findGreatest hjl hj)) hij
  have hlen := (List.getElem?_eq_some_iff.mp hn).1
  have ib : i < sp.length := Nat.lt_of_le_of_lt hil hlen
  let start := sp[i]
  have atStart : sp[i]? = some start := List.getElem?_eq_getElem ib
  obtain ⟨k, hk⟩ := exists_segEnd atStart hf
  refine ⟨i, k, hil, ?_, hi, hk⟩
  apply Nat.lt_of_not_ge
  intro hkl
  obtain ⟨last, atLast, hlast, hdone⟩ := hk.2.1
  rcases Nat.eq_or_lt_of_le hkl with rfl | hkl
  · have eq := Option.some.inj (atLast.symm.trans hn)
    subst last
    rw [hq] at hlast
    cases hlast
  · have kb : k + 1 < sp.length := Nat.lt_of_le_of_lt (by omega) hlen
    let next := sp[k + 1]
    have atNext : sp[k + 1]? = some next := List.getElem?_eq_getElem kb
    have hnext := spine_next F.run k last next atLast atNext
    rcases continuing_kind hnext with hquiet | hran | hd
    · rw [hquiet] at hlast
      cases hlast
    · have hnew : SegStart sp (k + 1) := .inr (.inl ⟨last, by omega, by rw [Nat.add_sub_cancel]; exact atLast, hran⟩)
      exact notStart (j := k + 1) (by have := hk.1; omega) (by omega) hnew
    · have hki : k ≠ i := fun eq => Bool.false_ne_true ((hdone eq).symm.trans hd)
      have hi' := hk.1
      exact notStart (j := k) (by omega) hkl.le (.inr (.inr ⟨last, atLast, hd⟩))

private theorem startOff_lt_of_resumes {F n : Frame.Run.Node} {i d : Nat}
    (hi : SegStart (Frame.Run.spine F.run) i) (hn : (Frame.Run.spine F.run)[i]? = some n)
    (hd : (spinePos F.run)[i]? = some d) (hne : i ≠ 0) (hq : IsCallNode n = false) :
    segStartOff (Frame.Run.spine F.run) (spinePos F.run) i < d := by
  rcases hi with h | ⟨prev, hp, hprev, hran⟩ | ⟨cur, hcur, hdone⟩
  · exact (hne h).elim
  · have hb : i - 1 < (spinePos F.run).length := by
      have := (List.getElem?_eq_some_iff.mp hd).1
      omega
    let before := (spinePos F.run)[i - 1]
    have hd' : (spinePos F.run)[i - 1]? = some before := List.getElem?_eq_getElem hb
    have hs : (spinePos F.run)[i - 1 + 1]? = some d := by
      rw [show i - 1 + 1 = i by omega]; exact hd
    have hgap := (((spine_events F.run [] true true [] 0 (i - 1) prev before hprev hd').2 d hs).2 hran).1
    unfold segStartOff
    rw [hprev, Option.map_some, hran, ite_eq_left ⟨hp, rfl⟩, hd, Option.getD_some]
    omega
  · have eq := Option.some.inj (hcur.symm.trans hn)
    subst cur
    rw [done_is_call hdone] at hq
    cases hq

private theorem spine_offsets_strict {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {i k d e : Nat} (hi : (spinePos t)[i]? = some d)
    (hk : (spinePos t)[k]? = some e) (hik : i < k) : d < e := by
  induction k generalizing e with
  | zero => exact (Nat.not_lt_zero _ hik).elim
  | succ k ih =>
    have hb : k < (spinePos t).length := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      omega
    have kb : k < (Frame.Run.spine t).length := by rw [← spinePos_length]; exact hb
    let prev := (spinePos t)[k]
    let n := (Frame.Run.spine t)[k]
    have hp : (spinePos t)[k]? = some prev := List.getElem?_eq_getElem hb
    have hn : (Frame.Run.spine t)[k]? = some n := List.getElem?_eq_getElem kb
    have hlow : d ≤ prev := by
      by_cases ik : i = k
      · rw [ik, hp, Option.some.injEq] at hi
        exact Nat.le_of_eq hi.symm
      · exact (ih hp (by omega)).le
    have hf := (spine_events t [] true true [] 0 k n prev hn hp).2 e hk
    have hhigh : prev < e := by
      cases hr : IsRanCall n with
      | false => rw [hf.1 hr]; omega
      | true => exact Nat.lt_trans (Nat.lt_succ_self _) ((hf.2 hr).1)
    exact Nat.lt_of_le_of_lt hlow hhigh

/-- Every kept place at or after the root which is not an ordinary boundary lies strictly
inside the manager segment that contains its quiet nonentry spine visit. -/
theorem inside_segment_of_kept_not_boundary {hist : History} {p j : hist.Place}
    (hr : ManagerRooted hist p) (hpj : p ≤ j) (hkeep : (hist.pt j).kept = true)
    (hbd : ¬ Boundary hist p j) : InManagerSegment hist p j.val := by
  have notNamed : ¬ Named hist j := fun h => hbd (Or.inr (Or.inl ⟨hkeep, h⟩))
  obtain ⟨ctx, v, hf, hrun, hv, hs, hspawn, hfinish⟩ := not_named_facts notNamed
  obtain ⟨entry, w, offset, hloc, he, hwstart, l, hnode, hd, hview⟩ := visit_on_spine hist j v hv
  have hlne : l ≠ 0 := by
    intro eq
    rw [hview, eq] at hs
    change true = false at hs
    cases hs
  have hctx : v.node.start.context = w.node.start.context :=
    spine_context w.node.run v.node (List.mem_of_getElem? hnode)
  have hruns : RunsAs manager w.node.start.context = true := by
    rw [← hctx, Option.some.inj ((point_shape hist j).visitFrame v hv |>.symm.trans hf)]
    exact hrun
  have heafter : p ≤ entry := entry_le_of_quiet hr.2
    (beq_iff_eq.mp hruns) he hwstart hnode hd (by rw [hloc]; exact hpj)
  obtain ⟨_, placed, _⟩ := spine_bridge hist entry.val (hist.pt entry) w
    (getElem?_pt hist entry) he hwstart
  obtain ⟨pt, atPt, _, _, _, _, hentryKept, _, _, _⟩ := placed l v.node offset hnode hd
  rw [hloc, getElem?_pt hist j, Option.some.injEq] at atPt
  have hwkeep : (hist.pt entry).kept = true := hentryKept.symm.trans (atPt ▸ hkeep)
  have hboth := (point_shape hist entry).visitKept w he
  rw [hwkeep] at hboth
  obtain ⟨hwk, hwc⟩ := Bool.and_eq_true_iff.mp hboth.symm
  have hfini := history_kept_visit_finishes he hwkeep
  have hqcall : IsCallNode v.node = false := by rw [← spawn_flag, hspawn]; rfl
  have hqfinish : IsFinishNode v.node = false := Bool.eq_false_iff.mpr fun h => hfinish ((finish_flag v).mpr h)
  have hquiet : (IsCallNode v.node || IsFinishNode v.node) = false := by rw [hqcall, hqfinish]; rfl
  obtain ⟨i, k, hil, hlk, hi, hend⟩ := quiet_spine_segment hnode hfini hquiet
  obtain ⟨_, _, d, hid, hkd, _⟩ := segment_bridge hist entry w he hwstart i k hi hend
  refine ⟨entry, w, heafter, he, hwstart, hwk, hwc, hruns, i, k, _, hi, hend, hkd, ?_, ?_⟩
  · by_cases eq : i = l
    · subst i
      rw [hid, Option.some.injEq] at hd
      have hlt := startOff_lt_of_resumes hi hnode hid hlne hqcall
      omega
    · have hdle : segStartOff (Frame.Run.spine w.node.run) (spinePos w.node.run) i ≤ d := by
        unfold segStartOff
        rw [hid, Option.getD_some]
        split <;> omega
      have hlt := spine_offsets_strict w.node.run hid hd (by omega)
      omega
  · have hlt := spine_offsets_strict w.node.run hd hkd hlk
    omega


/-- At or after the root, the fee boundary test removes an ordinary boundary exactly when
some indexed entry contributes an outcome other than the empty credit list there. -/
theorem feeBoundary_iff_ordinary {hist : History} {p j : hist.Place} {key : PoolKey} {side : Side}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hp : p ≤ j) :
    FeeBoundary hist key side p.val j.val ↔ Boundary hist p j ∧
      ∀ k pt, hist.points[k]? = some pt → p.val ≤ k → updOf hist.points k pt = some j.val →
        frameCredits hist.points key side k pt = .ok [] := by
  classical
  constructor
  · intro h
    refine ⟨?_, h.2.2.2⟩
    by_contra hb
    have hkeep := h.2.1 (hist.pt j) (getElem?_pt hist j)
    exact h.2.2.1 (inside_segment_of_kept_not_boundary hr hp hkeep hb)
  · intro ⟨hb, hc⟩
    refine ⟨j.isLt, ?_, ordinary_boundary_outside hyps hr hb, hc⟩
    intro pt hpt
    rw [getElem?_pt hist j, Option.some.injEq] at hpt
    exact hpt ▸ boundary_kept hr hb

/-- An ordinary boundary skipped by the fee partition has a particular updating entry with
a credit outcome that isn't empty. -/
theorem update_of_skipped_ordinary_boundary {hist : History} {p q : hist.Place} {key : PoolKey} {side : Side}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hpq : p ≤ q) (hb : Boundary hist p q)
    (hskip : ¬ FeeBoundary hist key side p.val q.val) :
    ∃ entry : hist.Place, p ≤ entry ∧ updOf hist.points entry.val (hist.pt entry) = some q.val ∧
      frameCredits hist.points key side entry.val (hist.pt entry) ≠ .ok [] := by
  classical
  by_contra hno
  apply hskip
  apply (feeBoundary_iff_ordinary hyps hr hpq).mpr
  refine ⟨hb, fun j pt hpt hp hu => ?_⟩
  let entry : hist.Place := ⟨j, (List.getElem?_eq_some_iff.mp hpt).1⟩
  have eq := pt_of_getElem? hpt entry.isLt
  by_contra h
  exact hno ⟨entry, hp, eq ▸ hu, eq ▸ h⟩

end Blanc.V4.Proof
