import Blanc.Lift.UniswapV4.PoolManager.FeeBoundaryCode
import Blanc.Uniswap.V4.Proof.FeeHopClassSegment

/-! Locate the actual indexed segment containing the frozen fee update. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4
open Blanc.Lift.UniswapV4.PoolManager

private theorem spine_next_at {F n u : Frame.Run.Node} {i : Nat}
    (hi : (Frame.Run.spine F.run)[i]? = some n) (hu : n.parentNext = some u) :
    (Frame.Run.spine F.run)[i + 1]? = some u := by
  rw [← List.getElem?_drop, ← spine_drop F.run i n hi,
    Blanc.Lift.spine_of_parentNext_some hu, List.getElem?_cons_succ]
  exact spine_zero u.run

private theorem frame_site_on_spine {hist : History} {entry site : hist.Place}
    {v caller : Frame.Run.Visit}
    (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true)
    (hvisit : (hist.pt site).visit = some caller) (hpath : caller.path = v.path)
    (hsite : (hist.pt site, site.val) ∈ frameWindow hist.points entry.val v.path) :
    ∃ i d : Nat, (Frame.Run.spine v.node.run)[i]? = some caller.node ∧
      (spinePos v.node.run)[i]? = some d ∧ site.val = entry.val + d := by
  obtain ⟨owner, w, d, loc, hw, hws, hown⟩ := visit_on_spine hist site caller hvisit
  obtain ⟨i, hi, hd, hview⟩ := hown
  have hn : caller.frameStart = false := Bool.eq_false_iff.mpr fun h =>
    no_same_path_entry_in_window hv hs hvisit h hpath hsite
  have afterOwner : owner < site := by
    have hle : owner ≤ site := by change owner.val ≤ site.val; omega
    rcases eq_or_lt_of_le hle with he | h
    · subst site
      rw [hw, Option.some.injEq] at hvisit
      subst caller
      rw [hws] at hn
      cases hn
    · exact h
  have hother := frameWindow_through_visit hw hws hi hd afterOwner (by rw [loc])
  have hcaller := congrArg Frame.Run.Visit.path hview
  change caller.path = w.path at hcaller
  have owners := frameWindow_unique_owner hv hs hw hws (hpath.symm.trans hcaller) hsite hother
  subst owner
  rw [hv, Option.some.injEq] at hw
  subst w
  exact ⟨i, d, hi, hd, loc.symm⟩

/-- The selected before-call is a specific kept call visit of the original entered frame. -/
private theorem beforeCall_placed {hist : History} {entry : hist.Place} {v : Frame.Run.Visit}
    {sel : Nat} {c : Frame.Run.Node}
    (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true) (hk : v.kept = true)
    (hr : (hist.pt entry).rootCommits = true) (hquiet : IsCallNode v.node = false)
    (hb : beforeCall v.node sel = some c) :
    ∃ (site : hist.Place) (caller : Frame.Run.Visit) (sp : Spawn) (i d : Nat),
      (hist.pt site).visit = some caller ∧ caller.node = c ∧ caller.path = v.path ∧
      spawnOf caller = some sp ∧ (hist.pt site).kept = true ∧
      (hist.pt site, site.val) ∈ frameWindow hist.points entry.val v.path ∧
      (Frame.Run.spine v.node.run)[i]? = some c ∧ (spinePos v.node.run)[i]? = some d ∧
      site.val = entry.val + d ∧
      beforeCallback hist.points entry.val v.path sel =
        some (sp, returnPlace hist.points entry.val v.path site.val sp) := by
  cases hf : firstCall hist.points entry.val v.path with
  | none =>
    rw [beforeCall, firstCallNode_of_history hv hs hquiet, hf] at hb
    cases hb
  | some pair =>
    obtain ⟨site, caller, sp, rfl, hver, hpath, hspawn, hkeep, hmem⟩ :=
      firstCall_at_entry hv hs hk hr hf
    have hc := beforeCall_of_history_site hv hs hquiet hf hver hspawn (sel := sel)
    rw [hb] at hc
    have hsel : calldataSelector sp.child.message.context.calldata = sel := by
      by_contra hn
      rw [ite_eq_right hn] at hc
      cases hc
    rw [ite_eq_left hsel, Option.some.injEq] at hc
    subst c
    obtain ⟨i, d, hi, hd, hsite⟩ := frame_site_on_spine hv hs hver hpath hmem
    refine ⟨site, caller, sp, i, d, hver, rfl, hpath, hspawn, hkeep, hmem, hi, hd, hsite, ?_⟩
    unfold beforeCallback
    rw [hf]
    change (match (hist.pt site).visit.bind spawnOf with
      | some s => if calldataSelector s.child.message.context.calldata = sel then
          some (s, returnPlace hist.points entry.val v.path site.val s) else none
      | none => none) = _
    rw [hver, Option.bind_some, hspawn]
    change (if calldataSelector sp.child.message.context.calldata = sel then
      some (sp, returnPlace hist.points entry.val v.path site.val sp) else none) = _
    rw [ite_eq_left hsel]

private theorem beforeCallback_none_of_beforeCall_none {hist : History} {entry : hist.Place} {v : Frame.Run.Visit}
    {sel : Nat} (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true)
    (hquiet : IsCallNode v.node = false) (hb : beforeCall v.node sel = none) :
    beforeCallback hist.points entry.val v.path sel = none := by
  have he := beforeSpawn_of_history hv hs hquiet sel
  rw [beforeSpawn, hb, Option.bind_none] at he
  cases h : beforeCallback hist.points entry.val v.path sel with
  | none => rfl
  | some pair => rw [h, Option.map_some] at he; cases he

private theorem call_kind_of_resumes {v : Frame.Run.Visit} {sp : Spawn} {u : Frame.Run.Node}
    (hsp : spawnOf v = some sp) (hn : v.node.parentNext = some u) :
    (sp.atEntry = true ∧ IsDoneCall v.node = true) ∨ (sp.atEntry = false ∧ IsRanCall v.node = true) := by
  rcases v with ⟨⟨r, out, t⟩, path, kept, starts, enc⟩
  cases t with
  | halt | callRanEnd | callDoneEnd => cases hn
  | next => cases hsp
  | callDone => cases hsp; exact .inl ⟨rfl, rfl⟩
  | callRan => cases hsp; exact .inr ⟨rfl, rfl⟩

private theorem end_after_immediate_update {F n u : Frame.Run.Node} {i k : Nat}
    (hi : (Frame.Run.spine F.run)[i]? = some n) (hu : (Frame.Run.spine F.run)[i + 1]? = some u)
    (hend : SegEnd (Frame.Run.spine F.run) i k)
    (hfst : IsDoneCall n = true ∨ (IsCallNode n || IsFinishNode n) = false)
    (hnext : (IsCallNode u || IsFinishNode u) = false) : i + 1 < k := by
  obtain ⟨hik, ⟨m, hm, hnamed, notDone⟩, _⟩ := hend
  have ne0 : k ≠ i := by
    intro eq
    subst k
    rw [hi, Option.some.injEq] at hm
    subst m
    rcases hfst with hd | hq
    · rw [hd] at notDone
      cases notDone rfl
    · rw [hq] at hnamed
      cases hnamed
  have ne1 : k ≠ i + 1 := by
    intro eq
    subst k
    rw [hu, Option.some.injEq] at hm
    subst m
    rw [hnext] at hnamed
    cases hnamed
  omega

/-- The selected update lies in a specific half-open ordinary segment of its entered frame. -/
structure FeeUpdateSegment (hist : History) (p entry a b : hist.Place) (v : Frame.Run.Visit)
    (sel : Nat) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node) : Prop where
  located : FeeSegmentLocation hist p entry a b v n m
  next : NextBoundary hist p a b
  spine : ∃ i k d, SegmentSpineAt hist entry a b v i k d n m
  updateStart : IsUpdateStart v.node sel prev n
  updateBounds : a.val ≤ updatePlace hist.points entry.val v.path sel ∧
    updatePlace hist.points entry.val v.path sel < b.val

private theorem assemble_update_segment {hist : History} {p entry a : hist.Place}
    {v : Frame.Run.Visit} {sel i k d : Nat} {prev : Option Frame.Run.Node} {n : Frame.Run.Node}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hcov : UnderManagerForks hist)
    (hp : p ≤ entry) (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true)
    (hk : v.kept = true) (hc : (hist.pt entry).rootCommits = true)
    (hruns : RunsAs manager v.node.start.context = true)
    (hA : Boundary hist p a) (hhash : visitHash manager (hist.pt a) = none)
    (hi : SegStart (Frame.Run.spine v.node.run) i) (hend : SegEnd (Frame.Run.spine v.node.run) i k)
    (hn : (Frame.Run.spine v.node.run)[i]? = some n) (hd : (spinePos v.node.run)[i]? = some d)
    (ha : a.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i)
    (hupdate : IsUpdateStart v.node sel prev n)
    (hlo : a.val ≤ updatePlace hist.points entry.val v.path sel)
    (hhi : updatePlace hist.points entry.val v.path sel < entry.val + d + (k - i))
    (hdoneAt : IsDoneCall n = true → a.val = entry.val + d) :
    ∃ (b : hist.Place) (m : Frame.Run.Node), FeeUpdateSegment hist p entry a b v sel prev n m := by
  obtain ⟨m, hm, hmode, _⟩ := hend.2.1
  obtain ⟨_, b, d₀, hd₀, hbOff, _, hb, _⟩ := segment_bridge hist entry v hv hs i k hi hend
  rw [hd, Option.some.injEq] at hd₀
  subst d₀
  have hab : a < b := by change a.val < b.val; omega
  have hea : entry ≤ a := by change entry.val ≤ a.val; omega
  have hstartKept := boundary_kept hr hA
  have hentKept : (hist.pt entry).kept = true := by
    rw [(point_shape hist entry).visitKept v hv, hk, hc]
    rfl
  obtain ⟨len, placed, _⟩ := spine_bridge hist entry.val (hist.pt entry) v (getElem?_pt hist entry) hv hs
  obtain ⟨pt, hpt, hvisit, _, _, _, keep, _, _, _⟩ := placed k m (d + (k - i)) hm hbOff
  rw [← Nat.add_assoc, ← hb, getElem?_pt hist b, Option.some.injEq] at hpt
  let endVisit := spineVisit m v.path v.kept true v.enclosing k
  have hvisit' : (hist.pt b).visit = some endVisit := hpt ▸ hvisit
  have hboundB : Boundary hist p b := by
    right
    left
    refine ⟨hpt ▸ keep.trans hentKept, ?_⟩
    unfold Named
    rw [(point_shape hist b).visitFrame endVisit hvisit']
    refine Or.inr (Or.inr ⟨endVisit, hvisit', Or.inr ?_⟩)
    rcases Bool.or_eq_true_iff.mp hmode with hcall | hfinish
    · exact Or.inl ((spawn_flag endVisit).trans hcall)
    · exact Or.inr ((finish_flag endVisit).mpr hfinish)
  have next : NextBoundary hist p a b := by
    refine ⟨hab, hboundB, fun q hqa hqb hq => ordinary_boundary_outside hyps hr hcov hq ?_⟩
    refine ⟨entry, v, hp, hv, hs, hk, hc, hruns, i, k, d + (k - i), hi, hend, hbOff, ?_, ?_⟩
    · rw [← ha]
      exact hqa
    · rw [← Nat.add_assoc, ← hb]
      exact hqb
  obtain ⟨_, _, hSegEnd, hl⟩ := segLink_of_indices hv hs hruns hn hm hi hend hd ha hb
    (le_trans hp hea) hab hhash
  exact ⟨b, m, ⟨hp, hea, hv, hs, hk, hc, hruns, hstartKept, hA, hSegEnd, hl,
    ⟨k, d + (k - i), hm, hbOff, by rw [← Nat.add_assoc, hb]⟩⟩, next,
    ⟨i, k, d, hn, hm, hi, hend, hd, ha, hb, hdoneAt⟩, hupdate, hlo, by rw [hb]; exact hhi⟩


private theorem call_has_visit_boundary {hist : History} {p site : hist.Place} {caller : Frame.Run.Visit}
    {sp : Spawn} (hv : (hist.pt site).visit = some caller) (hk : (hist.pt site).kept = true)
    (hs : spawnOf caller = some sp) : Boundary hist p site := by
  right
  left
  refine ⟨hk, ?_⟩
  unfold Named
  rw [(point_shape hist site).visitFrame caller hv]
  refine Or.inr (Or.inr ⟨caller, hv, Or.inr (Or.inl ?_)⟩)
  rw [hs]
  rfl

private theorem named_call_no_hash {hist : History} {site : hist.Place} {v : Frame.Run.Visit}
    (hv : (hist.pt site).visit = some v) (hr : RunsAs manager v.node.start.context = true)
    (hc : IsCallNode v.node = true) : visitHash manager (hist.pt site) = none := by
  obtain ⟨op, hop⟩ := Blanc.Lift.isCallNode_getOp hc
  unfold visitHash hashedAt?
  rw [hv]
  dsimp only
  rw [hr, ite_eq_left rfl, Frame.Running.getOp, hop]

private theorem done_start_not_return {F c : Frame.Run.Node} {i : Nat}
    (hF : ManagerFrame F) (hc : (Frame.Run.spine F.run)[i]? = some c) (hcall : IsCallNode c = true) :
    ¬ (0 < i ∧ ((Frame.Run.spine F.run)[i - 1]?.map IsRanCall) = some true) := by
  rintro ⟨hi, hprev⟩
  obtain ⟨prev, hp, hran⟩ := Option.map_eq_some_iff.mp hprev
  have hcn : (Frame.Run.spine F.run)[i - 1 + 1]? = some c := by rwa [Nat.sub_add_cancel hi]
  have hnext := spine_next F.run (i - 1) prev c hp hcn
  have hno := managerFrame_resume_not_call hF prev (List.mem_of_getElem? hp)
    (isRanCall_isCallNode hran).1 c hnext
  rw [hcall] at hno
  cases hno

private theorem ran_beforeCall_boundary {hist : History} {p entry site : hist.Place}
    {v caller : Frame.Run.Visit} {u : Frame.Run.Node} {sp : Spawn} {i d e : Nat}
    (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true) (hk : v.kept = true)
    (hc : (hist.pt entry).rootCommits = true)
    (horig : (Frame.Run.spine v.node.run)[i]? = some caller.node)
    (hnext : (Frame.Run.spine v.node.run)[i + 1]? = some u)
    (hd : (spinePos v.node.run)[i]? = some d) (he : (spinePos v.node.run)[i + 1]? = some e)
    (hsite : site.val = entry.val + d) (hat : sp.atEntry = false) (hr : IsRanCall caller.node = true) :
    ∃ a : hist.Place, Boundary hist p a ∧ visitHash manager (hist.pt a) = none ∧
      a.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) (i + 1) ∧
      a.val < entry.val + e ∧
      returnPlace hist.points entry.val v.path site.val sp = a.val := by
  obtain ⟨_, _, following⟩ := spine_bridge hist entry.val (hist.pt entry) v (getElem?_pt hist entry) hv hs
  obtain ⟨gap, ⟨pt, hpt, hclose, hnone, _, _, hpath, hkeep, _, _⟩, inside⟩ :=
    (following i caller.node u d e horig hnext hd he).2 hr
  let a : hist.Place := ⟨entry.val + e - 1, (List.getElem?_eq_some_iff.mp hpt).1⟩
  have ap := pt_of_getElem? hpt a.isLt
  have closes : (hist.pt a).closes = true := ap ▸ hclose
  have none : (hist.pt a).visit = none := ap ▸ hnone
  have path : (hist.pt a).path = some v.path := ap ▸ hpath
  have hkept : (hist.pt a).kept = true := by
    rw [ap, hkeep, (point_shape hist entry).visitKept v hv, hk, hc]
    rfl
  have after : entry < a := by change entry.val < entry.val + e - 1; omega
  have before : a.val < entry.val + e := by change entry.val + e - 1 < entry.val + e; omega
  have afterSite : site < a := by change site.val < entry.val + e - 1; omega
  have hmem := frameWindow_through_visit hv hs hnext he after before.le
  have hreturn := returnPlace_accepts hat afterSite hmem closes path (fun q lo hi => by
    have hl : entry.val + d < q.val := by rw [← hsite]; exact lo
    have hu : q.val + 1 < entry.val + e := by
      change q.val < entry.val + e - 1 at hi
      omega
    obtain ⟨point, π, hp, hpath, hlen, _⟩ := inside q.val hl hu
    rw [getElem?_pt hist q, Option.some.injEq] at hp
    exact ⟨π, hp ▸ hpath, hlen⟩)
  have hnamed : Named hist a := by
    unfold Named
    split
    · trivial
    · exact Or.inr (Or.inl closes)
  refine ⟨a, Or.inr (Or.inl ⟨hkept, hnamed⟩), ?_, ?_, before, hreturn⟩
  · unfold visitHash
    rw [none]
  · unfold segStartOff
    rw [Nat.add_sub_cancel, horig, Option.map_some, hr,
      ite_eq_left ⟨Nat.succ_pos _, rfl⟩, he, Option.getD_some]
    change entry.val + e - 1 = entry.val + (e - 1)
    omega

/-- Locate the frozen update of a kept manager entry in its actual ordinary-boundary segment.
The three cases follow the selected node: entry, a callback completed at entry, or a ran callback. -/
theorem fee_updateSegment {hist : History} {p entry : hist.Place} {v : Frame.Run.Visit}
    (hyps : FeeHyps) (hr : ManagerRooted hist p) (hcov : UnderManagerForks hist) (hp : p ≤ entry)
    (hv : (hist.pt entry).visit = some v) (hs : v.frameStart = true) (hk : v.kept = true)
    (hc : (hist.pt entry).rootCommits = true) (hruns : RunsAs manager v.node.start.context = true)
    (sel : Nat) :
    ∃ (a b : hist.Place) (prev : Option Frame.Run.Node) (n m : Frame.Run.Node),
      FeeUpdateSegment hist p entry a b v sel prev n m := by
  obtain ⟨hF, hfin, _⟩ := hyps.frames hist hcov p entry.val v hr
    ⟨hp, hist.pt entry, getElem?_pt hist entry, hv, hs, hk, hc, hruns⟩
  have hquiet := hyps.entryNotCall v.node hF
  obtain ⟨u, hu⟩ := fee_updateNode_exists hyps hr hcov hp hv hs hk hc hruns sel
  cases hb : beforeCall v.node sel with
  | none =>
    have hn : v.node.parentNext = some u := by rw [updateNode, hb] at hu; exact hu
    have atZero : (Frame.Run.spine v.node.run)[0]? = some v.node := spine_zero v.node.run
    have zeroOffset := spinePos_zero v.node.run
    have atOne := spine_next_at atZero hn
    obtain ⟨k, hend⟩ := exists_segEnd atZero hfin
    have hFirst : (IsCallNode v.node || IsFinishNode v.node) = false := by
      rw [hquiet, hyps.entryNotFinish v.node hF]
      rfl
    obtain ⟨hcall, hfin'⟩ := managerFrame_entry_next_quiet hF hn
    have hNext : (IsCallNode u || IsFinishNode u) = false := by rw [hcall, hfin']; rfl
    have hgt := end_after_immediate_update atZero atOne hend (Or.inr hFirst) hNext
    have hidx : entry.val = entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) 0 := by
      unfold segStartOff
      rw [ite_eq_right (fun h => (Nat.lt_irrefl 0) h.1), zeroOffset, Option.getD_some, Nat.add_zero]
    have hbd : Boundary hist p entry := .inr (.inr (.inr ⟨v, hv, hs, hk, hc⟩))
    have hhash : visitHash manager (hist.pt entry) = none := by
      unfold visitHash hashedAt?
      rw [hv]
      dsimp only
      rw [hruns, ite_eq_left rfl, hF.entered.stack]
      split <;> first | rfl | contradiction
    have hUpd : IsUpdateStart v.node sel none v.node := by rw [IsUpdateStart, hb]; exact ⟨rfl, rfl⟩
    have atUpdate : updatePlace hist.points entry.val v.path sel = entry.val + 1 := by
      rw [updatePlace, beforeCallback_none_of_beforeCall_none hv hs hquiet hb]
    obtain ⟨b, m, aligned⟩ := assemble_update_segment hyps hr hcov hp hv hs hk hc hruns hbd hhash
      (.inl rfl) hend atZero zeroOffset hidx hUpd (by omega) (by omega) (fun _ => (Nat.add_zero _).symm)
    exact ⟨entry, b, none, v.node, m, aligned⟩
  | some c =>
    have hn : c.parentNext = some u := by rw [updateNode, hb] at hu; exact hu
    obtain ⟨site, caller, sp, i, d, hver, cn, hpath, hspawn, siteKept, hmem,
      atCall, callOffset, siteIndex, callback⟩ := beforeCall_placed hv hs hk hc hquiet hb
    subst c
    have atNext := spine_next_at atCall hn
    have hcall : IsCallNode caller.node = true := isCallNode_of_spawn hspawn
    have hm := List.mem_of_getElem? atCall
    have hcaller : RunsAs manager caller.node.start.context = true := by
      rw [spine_context v.node.run caller.node hm]
      exact hruns
    rcases call_kind_of_resumes hspawn hn with ⟨atEntry, done⟩ | ⟨ranEntry, ran⟩
    · obtain ⟨k, hend⟩ := exists_segEnd atCall hfin
      obtain ⟨hcall', hfinish'⟩ := managerFrame_resume_quiet hF hm hcall hn
      have hNext : (IsCallNode u || IsFinishNode u) = false := by rw [hcall', hfinish']; rfl
      have hgt := end_after_immediate_update atCall atNext hend (Or.inl done) hNext
      have hidx : site.val =
          entry.val + segStartOff (Frame.Run.spine v.node.run) (spinePos v.node.run) i := by
        unfold segStartOff
        rw [ite_eq_right (done_start_not_return hF atCall hcall), callOffset, Option.getD_some]
        exact siteIndex
      have notRan : IsRanCall caller.node = false := Bool.eq_false_iff.mpr fun h =>
        Bool.false_ne_true ((isRanCall_isCallNode h).2.symm.trans done)
      have hUpd : IsUpdateStart v.node sel none caller.node := by
        simp only [IsUpdateStart, hb, notRan, Bool.false_eq_true, ↓reduceIte]
        exact ⟨trivial, trivial⟩
      have atUpdate : updatePlace hist.points entry.val v.path sel = site.val + 1 := by
        rw [updatePlace, callback]
        change returnPlace hist.points entry.val v.path site.val sp = _
        rw [returnPlace, atEntry, ite_eq_left rfl]
      obtain ⟨b, m, aligned⟩ := assemble_update_segment hyps hr hcov hp hv hs hk hc hruns
        (call_has_visit_boundary hver siteKept hspawn) (named_call_no_hash hver hcaller hcall)
        (.inr (.inr ⟨caller.node, atCall, done⟩)) hend atCall callOffset hidx hUpd
        (by omega) (by omega) (fun _ => siteIndex)
      exact ⟨site, b, none, caller.node, m, aligned⟩
    · have pbound : i + 1 < (spinePos v.node.run).length := by
        rw [spinePos_length]
        exact (List.getElem?_eq_some_iff.mp atNext).1
      let e := (spinePos v.node.run)[i + 1]
      have atOffset : (spinePos v.node.run)[i + 1]? = some e := List.getElem?_eq_getElem pbound
      obtain ⟨a, hA, hhash, hidx, hlt, hreturn⟩ :=
        ran_beforeCall_boundary hv hs hk hc atCall atNext callOffset atOffset siteIndex ranEntry ran
      obtain ⟨k, hend⟩ := exists_segEnd atNext hfin
      have hstart : SegStart (Frame.Run.spine v.node.run) (i + 1) :=
        .inr (.inl ⟨caller.node, Nat.succ_pos _, by rwa [Nat.add_sub_cancel], ran⟩)
      have hUpd : IsUpdateStart v.node sel (some caller.node) u := by
        simp only [IsUpdateStart, hb, ran, ↓reduceIte]
        exact ⟨trivial, hn⟩
      have atUpdate : updatePlace hist.points entry.val v.path sel = a.val := by
        rw [updatePlace, callback]
        exact hreturn
      have noDone : IsDoneCall u = false := by
        have hNoCall := managerFrame_resume_not_call hF caller.node hm hcall u hn
        cases hd : IsDoneCall u with
        | false => rfl
        | true =>
          have hu' : IsCallNode u = true := by
            rcases u with ⟨r, o, t⟩
            cases t <;> first | rfl | cases hd
          rw [hu'] at hNoCall
          cases hNoCall
      obtain ⟨b, m, aligned⟩ := assemble_update_segment hyps hr hcov hp hv hs hk hc hruns hA hhash
        hstart hend atNext atOffset hidx hUpd (by rw [atUpdate])
        (by rw [atUpdate]; omega) (fun hd => by rw [noDone] at hd; cases hd)
      exact ⟨a, b, some caller.node, u, m, aligned⟩

end Blanc.V4.Proof
