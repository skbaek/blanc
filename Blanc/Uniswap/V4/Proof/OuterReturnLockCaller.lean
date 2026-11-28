import Blanc.Uniswap.V4.Proof.OuterReturnLockFinish
import Blanc.Uniswap.V4.Proof.OuterReturnLockRoot
import Blanc.Uniswap.V4.Proof.SegmentLocksHistory

/-! A finishing outermost frame retains its incoming scan entry. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem finishing_visit_no_spawn {v : Frame.Run.Visit} (h : IsFinishNode v.node = true) :
    spawnOf v = none := by
  unfold IsFinishNode at h
  split at h
  · rename_i hh
    unfold spawnOf
    rw [hh]
  · cases h

private theorem visit_depth_before {hist : History} {entry a j : hist.Place} {F v : Frame.Run.Visit} {k d : Nat}
    (hentry : (hist.pt entry).visit = some F) (hs : F.frameStart = true)
    (hk : (Frame.Run.spine F.node.run)[k]? = some v.node) (hd : (spinePos F.node.run)[k]? = some d)
    (ha : entry.val + d = a.val) (hej : entry ≤ j) (hja : j ≤ a) :
    F.enclosing.length + 1 ≤ (hist.pt j).openFrames.length := by
  let E := Frame.Run.eventsFrom F.node.run F.path F.kept true F.enclosing 0
  have hlim : d < E.length := (List.getElem?_eq_some_iff.mp
    (spine_events F.node.run F.path F.kept true F.enclosing 0 k v.node d hk hd).1).1
  have hqj : entry.val ≤ j.val := hej
  have hjv : j.val ≤ a.val := hja
  have hj : j.val - entry.val < E.length := by omega
  let ev := E[j.val - entry.val]
  have atEv : E[j.val - entry.val]? = some ev := List.getElem?_eq_getElem hj
  obtain ⟨bn, c, _, _, eventAt⟩ := frame_points (getElem?_pt hist entry) hentry hs
  obtain ⟨o, hp⟩ := eventAt (j.val - entry.val) ev atEv
  rw [show entry.val + (j.val - entry.val) = j.val by omega, getElem?_pt hist j, Option.some.injEq] at hp
  rw [hp]
  exact events_open_depth F.node.run F.node.exit rfl F.path F.kept true F.enclosing 0 ev
    (List.mem_of_getElem? atEv) bn c o

private theorem body_depth {hist : History} (j : hist.Place) (tok : Address) (bal : World → Nat) (p : hist.Place) :
    (hist.pt j).openFrames.tail.length ≤ (scanBody (scan hist tok bal p j)).length := by
  unfold scan
  rw [scanBody_length]
  cases (hist.pt j).visit.bind spawnOf with
  | none => exact le_refl _
  | some sp =>
    dsimp only
    split
    · exact le_refl _
    · rw [List.length_tail]; omega

/-- An outermost finishing frame entered locked. At a nested entry, its actual incoming call
stays on the stack through the finishing visit, with every site in its suffix outside the manager. -/
theorem outer_finishing_entry_locked {hist : History} {p a entry : hist.Place} {F v : Frame.Run.Visit}
    {tok : Address} {bal : World → Nat} {k d : Nat}
    (rooted : ManagerRooted hist p) (hpage : p ≤ entry) (hentry : (hist.pt entry).visit = some F)
    (hs : F.frameStart = true) (run : RunsAs manager F.node.start.context = true)
    (hv : (hist.pt a).visit = some v) (ha : entry.val + d = a.val)
    (hk : (Frame.Run.spine F.node.run)[k]? = some v.node) (hd : (spinePos F.node.run)[k]? = some d)
    (sameVisit : v = spineVisit v.node F.path F.kept true F.enclosing k)
    (finished : IsFinishNode v.node = true) (outer : ∀ ctx ∈ F.enclosing, RunsAs manager ctx = false)
    (locks : StackLocks hist tok bal p a) : Locked F.node.start.state.world := by
  rcases frame_entry_site hentry hs with direct | ⟨j, w, sp, adj, hw, hsp, hmode, hent, henc⟩
  · exact topLevel_entry_locked hentry hs direct
  have hpa : p < entry := by
    refine lt_of_le_of_ne hpage ?_
    intro equal
    have active : F.node.start.context ∈ (hist.pt entry).openFrames := by
      rw [visit_point hist entry.val (hist.pt entry) F (getElem?_pt hist entry) hentry]
      exact List.mem_cons_self
    rw [← equal] at active
    exact rooted.2.2.1 _ active (beq_iff_eq.mp run)
  have hpj : p.val ≤ j.val := by have hp : p.val < entry.val := hpa; omega
  obtain ⟨incoming, rest, opened, site, _, isSp, hrest⟩ := scan_visit_spawn hw hsp manager tok bal p.val
  have eMode : incoming.sp.atEntry = false := isSp ▸ hmode
  have bodyJ : scanBody (scan hist tok bal p j) = (incoming :: rest).map Open.shape :=
    scanBody_split (M := []) opened (nil_all_open _) (by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact eMode
      · exact hrest x hx)
  have lenJ : ((incoming :: rest).map Open.shape).length = F.enclosing.length := by
    have hsites := congrArg List.length (scan_frames manager tok bal p.val hist j).1
    rw [List.length_map, opened] at hsites
    unfold Point.openSites at hsites
    rw [hw, Option.bind_some, hsp] at hsites
    dsimp only at hsites
    rw [List.length_map, hsites, visit_point hist j.val (hist.pt j) w (getElem?_pt hist j) hw, henc]
  have hja : j ≤ a := by change j.val ≤ a.val; omega
  have hsave := scanBody_interval hja manager tok bal p.val
    (by change _ <:+ scanBody (scan hist tok bal p j); rw [bodyJ]) (by
      intro l hjl hla
      have hel : entry ≤ l := by change entry.val ≤ l.val; have hl : j.val < l.val := hjl; omega
      rw [lenJ]
      have hlo := visit_depth_before hentry hs hk hd ha hel hla
      have hb := body_depth l tok bal p
      rw [List.length_tail] at hb
      change _ ≤ (scanBody (scan hist tok bal p l)).length
      omega)
  change (incoming :: rest).map Open.shape <:+ scanBody (scan hist tok bal p a) at hsave
  have hnone := finishing_visit_no_spawn finished
  have ambientVisit := congrArg Frame.Run.Visit.enclosing sameVisit
  have ambient : v.enclosing = F.enclosing := ambientVisit
  have hframes : (hist.pt a).openFrames.tail = F.enclosing := by
    rw [visit_point hist a.val (hist.pt a) v (getElem?_pt hist a) hv, List.tail_cons, ambient]
  have lenA := scanBody_length hist a manager tok bal p.val
  change (scanBody (scan hist tok bal p a)).length = _ at lenA
  rw [hv, Option.bind_some, hnone] at lenA
  have lenA' : (scanBody (scan hist tok bal p a)).length = F.enclosing.length := lenA.trans (congrArg List.length hframes)
  have equal := hsave.eq_of_length (lenJ.trans lenA'.symm)
  have hmark (e : Open) (he : e ∈ (scan hist tok bal p a).stack) : e.sp.atEntry = false := by
    apply Bool.eq_false_iff.mpr
    intro ht
    obtain ⟨_, v', hv', hp, _⟩ := scan_markers manager tok bal p.val hist a e he ht
    have eq := Option.some.inj (hv'.symm.trans hv)
    subst v'
    rw [hnone] at hp
    cases hp
  have bodyA : scanBody (scan hist tok bal p a) = (scan hist tok bal p a).stack.map Open.shape :=
    scanBody_split (M := []) rfl (nil_all_open _) hmark
  rw [bodyA] at equal
  rcases haStack : (scan hist tok bal p a).stack with _ | ⟨e, tail⟩
  · rw [haStack, List.map_nil, List.map_cons] at equal
    cases equal
  have core : incoming.shape = e.shape := by
    rw [haStack, List.map_cons, List.map_cons, List.cons.injEq] at equal
    exact equal.1
  have hsite : e.site = j.val := (congrArg Shape.site core).symm.trans site
  have hsp : e.sp = sp := (congrArg Shape.sp core).symm.trans isSp
  have hentered : enter e.sp.child = .run F.node.start := by rw [hsp]; exact hent
  have ctx := Frame.enter_run_context hentered
  have hchild : MgrChild e := by unfold MgrChild; rw [← ctx]; exact run
  have hsN := (scan_frames manager tok bal p.val hist a).1
  change (scan hist tok bal p a).stack.map (·.siteCtx) = _ at hsN
  unfold Point.openSites at hsN
  rw [hv, Option.bind_some, hnone] at hsN
  change (scan hist tok bal p a).stack.map (·.siteCtx) = (hist.pt a).openFrames.tail at hsN
  rw [hframes] at hsN
  have hlocked := locks.outermostLocked 0 e (by rw [haStack, List.getElem?_cons_zero])
    (by rw [hsite]; exact hpj) hchild (by
      intro x hx
      apply outer x.siteCtx
      rw [← hsN]
      exact List.mem_map_of_mem (List.mem_of_mem_drop hx))
  have htrans := enterWith_transient hentered
  unfold Locked tload at hlocked ⊢
  rw [htrans]
  exact hlocked

/-- Apply `FinishLocked` at the actual last visit of an outermost manager frame. -/
theorem outer_finishing_visit_locked_of_history {hist : History} {p a : hist.Place} {v : Frame.Run.Visit}
    {tok : Address} {bal : World → Nat} (rooted : ManagerRooted hist p) (hpa : p ≤ a)
    (hv : (hist.pt a).visit = some v) (ha : (hist.pt a).kept = true)
    (run : RunsAs manager v.node.start.context = true) (finish : IsFinishNode v.node = true)
    (outer : ∀ ctx ∈ v.enclosing, RunsAs manager ctx = false) (locks : StackLocks hist tok bal p a)
    (rule : HistoryFinishLocked) : Locked (hist.world a) := by
  obtain ⟨entry, F, d, atA, hentry, hstart, k, hk, hd, sameVisit⟩ := visit_on_spine hist a v hv
  have ctx := spine_context F.node.run v.node (List.mem_of_getElem? hk)
  have hrun : RunsAs manager F.node.start.context = true := ctx ▸ run
  have hpe := entry_le_of_quiet rooted.2 (beq_iff_eq.mp hrun) hentry hstart hk hd (by rw [atA]; exact hpa)
  obtain ⟨_, placed, _⟩ := spine_bridge hist entry.val (hist.pt entry) F (getElem?_pt hist entry) hentry hstart
  obtain ⟨pt, place, _, _, _, _, hkept, _, _, _⟩ := placed k v.node d hk hd
  rw [atA, getElem?_pt hist a, Option.some.injEq] at place
  have hk' : (hist.pt entry).kept = true := hkept.symm.trans (place ▸ ha)
  have cover := congrArg Frame.Run.Visit.enclosing sameVisit
  have houter : ∀ ctx ∈ F.enclosing, RunsAs manager ctx = false := by
    rw [← (show v.enclosing = F.enclosing from cover)]
    exact outer
  have hlocked := outer_finishing_entry_locked rooted hpe hentry hstart hrun hv atA hk hd sameVisit
    finish houter locks
  exact locked_finishing_visit_of_history rooted hpe hentry hstart hrun hk' hv hk finish hlocked rule

/-- Apply `FinishLocked` at the actual last visit of an outermost manager frame. -/
theorem outer_finishing_visit_locked {hist : History} {p a : hist.Place} {v : Frame.Run.Visit}
    {tok : Address} {bal : World → Nat} (rooted : ManagerRooted hist p) (hpa : p ≤ a)
    (hv : (hist.pt a).visit = some v) (ha : (hist.pt a).kept = true)
    (run : RunsAs manager v.node.start.context = true) (finish : IsFinishNode v.node = true)
    (outer : ∀ ctx ∈ v.enclosing, RunsAs manager ctx = false) (locks : StackLocks hist tok bal p a)
    (code : ManagerCodeStatement) (rule : FinishLocked) : Locked (hist.world a) :=
  outer_finishing_visit_locked_of_history rooted hpa hv ha run finish outer locks (historyFinishLocked_of_rule code rule)

end Blanc.V4.Proof
