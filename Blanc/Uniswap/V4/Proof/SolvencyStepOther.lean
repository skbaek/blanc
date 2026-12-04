import Blanc.Uniswap.V4.Proof.SolvencyStepNext
import Blanc.Chain.ScanStep

/-!
# The steps outside manager segments: the stack's lock facts and what an arrival drops (part D6)

Goal `blanc-uniswap-line-v1`, unit hist-d6. For a step from a boundary `a` to the next place `b`
(`next_boundary_succ`), not an undoing:

* **the stack's lock facts carried** (`stackLocks_next`): by `Blanc.Chain.arrive_core_suffix` the
  stack at `b` is the entry `b` opens (if any) on a core-suffix of the stack at `a`, and `b` closes
  only entries of the stack at `a`; so clauses (i), (ii) and the outermost clause of (iii) hold at `b`
  from `a`, given the lock kept, given that the opened entry is sited in a frame not running as the
  manager with its checkpoint locked exactly when `b` is, and given clause (iii)'s first half at `b`.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-! ## Cores along a suffix -/

theorem core_index {T S : List Open} {d i : Nat} (h : T.map Open.core = (S.map Open.core).drop d) {e : Open}
    (he : T[i]? = some e) : ∃ y, S[d + i]? = some y ∧ y.core = e.core := by
  have h2 := congrArg (fun L => L[i]?) h
  simp only [List.getElem?_map, List.getElem?_drop, he, Option.map_some] at h2
  rcases hS : S[d + i]? with _ | y
  · rw [hS] at h2; cases h2
  · rw [hS, Option.map_some, Option.some.injEq] at h2
    exact ⟨y, rfl, h2.symm⟩

theorem core_drop {T S : List Open} {d i : Nat} (h : T.map Open.core = (S.map Open.core).drop d) :
    (T.drop i).map Open.core = (S.drop (d + i)).map Open.core := by
  rw [List.map_drop, h, List.drop_drop, List.map_drop]

theorem mem_of_core_map {A B : List Open} (h : A.map Open.core = B.map Open.core) {x : Open} (hx : x ∈ A) :
    ∃ y ∈ B, y.core = x.core := by
  have : x.core ∈ B.map Open.core := h ▸ List.mem_map_of_mem hx
  obtain ⟨y, hy, he⟩ := List.mem_map.mp this
  exact ⟨y, hy, he⟩

theorem sp_of_core {e e' : Open} (h : e'.core = e.core) : e'.sp = e.sp := by
  rw [← Open.core_sp e', h, Open.core_sp]

theorem siteCtx_of_core {e e' : Open} (h : e'.core = e.core) : e'.siteCtx = e.siteCtx := by
  rw [← Open.core_siteCtx e', h, Open.core_siteCtx]

theorem site_of_core {e e' : Open} (h : e'.core = e.core) : e'.site = e.site := by
  rw [← Open.core_site e', h, Open.core_site]

/-! ## The stack's lock facts across one arrival -/

/-- **The stack's lock facts at the next place.** From the facts at `a`: the lock kept from `a` to
`b`; the entry `b` opens, if any, is sited in a frame not running as the manager, with its
checkpoint locked exactly when `b` is; and clause (iii)'s first half at `b`. -/
theorem stackLocks_next {hist : History} {tok : Address} {bal : World → Nat} {p a b : hist.Place}
    (hnx : b.val = a.val + 1) (hres : (hist.pt b).restored = false) (hL : StackLocks hist tok bal p a)
    (hlock : Locked (hist.world b) ↔ Locked (hist.world a))
    (hpush : ∀ T e, pushedOpen? manager tok p.val (scan hist tok bal p a) (hist.pt b) T = some e →
      RunsAs manager e.siteCtx = false ∧ (Locked e.sp.child.checkpoint.world ↔ Locked (hist.world b)))
    (hnoframe : (∀ ctx ∈ (hist.pt b).openFrames, RunsAs manager ctx = false) → Locked (hist.world b)) :
    StackLocks hist tok bal p b := by
  obtain ⟨d, T, hst, hT, hcl⟩ := arrive_core_suffix manager tok bal p.val (scan hist tok bal p a) (hist.pt b) hres
  have hsb := scan_next hnx tok bal p
  rw [← hsb] at hst hcl
  -- the entries of the stack at `a`, with their cores
  have hfromT : ∀ x ∈ T, ∃ y ∈ (scan hist tok bal p a).stack, y.core = x.core := fun x hx => by
    have : x.core ∈ ((scan hist tok bal p a).stack.map Open.core).drop d := hT ▸ List.mem_map_of_mem hx
    obtain ⟨y, hy, he⟩ := List.mem_map.mp ((List.drop_subset _ _) this)
    exact ⟨y, hy, he⟩
  have hi : Locked (hist.world b) → ∀ e ∈ counted (scan hist tok bal p b), ∀ c, pendingAmount c e = 0 := by
    intro hl x hx c
    have hla := hlock.mp hl
    rcases List.mem_append.mp hx with hx | hx
    · rw [hst] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases hP : pushedOpen? manager tok p.val (scan hist tok bal p a) (hist.pt b) T with _ | e0
        · rw [hP] at hx; cases hx
        · rw [hP, Option.toList_some, List.mem_singleton] at hx
          subst hx
          exact pendingAmount_of_not_manager (hpush T x hP).1 c
      · obtain ⟨y, hy, he⟩ := hfromT x hx
        rw [pendingAmount_core he.symm]
        exact hL.lockedPending hla y (List.mem_append_left _ hy) c
    · obtain ⟨y, hy, he⟩ := hcl x (List.mem_of_mem_filter hx)
      rw [pendingAmount_core he]
      exact hL.lockedPending hla y (List.mem_append_left _ hy) c
  -- where an index of the stack at `b` lies
  have hidx : ∀ (i : Nat) (e : Open), (scan hist tok bal p b).stack[i]? = some e →
      (∃ T' e0, pushedOpen? manager tok p.val (scan hist tok bal p a) (hist.pt b) T' = some e0 ∧ i = 0 ∧ e = e0) ∨
      ∃ i', T[i']? = some e ∧ (scan hist tok bal p b).stack.drop i = T.drop i' := by
    intro i e he
    rw [hst] at he ⊢
    rcases hP : pushedOpen? manager tok p.val (scan hist tok bal p a) (hist.pt b) T with _ | e0
    · rw [hP, Option.toList_none, List.nil_append] at he
      rw [Option.toList_none, List.nil_append]
      exact Or.inr ⟨i, he, rfl⟩
    · rw [hP, Option.toList_some] at he
      rw [Option.toList_some]
      rcases i with _ | i
      · rw [List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at he
        exact Or.inl ⟨T, e0, hP, rfl, he.symm⟩
      · rw [List.singleton_append, List.getElem?_cons_succ] at he
        exact Or.inr ⟨i, he, by rw [List.singleton_append, List.drop_succ_cons]⟩
  refine ⟨hi, fun i e he hm e' he' c => ?_, hnoframe, fun i e he hpe hm hbel => ?_⟩
  · rcases hidx i e he with ⟨T', e0, hP, rfl, rfl⟩ | ⟨i', hTi, hdrop⟩
    · -- the opened entry: its child is entered locked, so `b` is locked, and (i) holds at `b`
      have hlb : Locked (hist.world b) := (hpush T' e hP).2.mp hm.2
      exact hi hlb e' (List.mem_append_left _ (List.mem_of_mem_drop he')) c
    · obtain ⟨y, hy, hye⟩ := core_index hT hTi
      have hmy : MgrChildLocked y := by unfold MgrChildLocked MgrChild at hm ⊢; rw [sp_of_core hye]; exact hm
      rw [hdrop] at he'
      have hc := core_drop (i := i') hT
      obtain ⟨z, hz, hze⟩ := mem_of_core_map hc he'
      rw [pendingAmount_core hze.symm]
      exact hL.belowLocked (d + i') y hy hmy z hz c
  · rcases hidx i e he with ⟨T', e0, hP, rfl, rfl⟩ | ⟨i', hTi, hdrop⟩
    · -- the opened entry: every open site runs as another account, so no manager frame is open
      refine (hpush T' e hP).2.mpr (hnoframe fun ctx hctx => ?_)
      obtain ⟨h1, -, -, -⟩ := scan_frames manager tok bal p.val hist b
      have hsite : (hist.pt b).openSites = (hist.pt b).openFrames := by
        unfold pushedOpen? at hP
        unfold Point.openSites
        rcases hv : (hist.pt b).visit with _ | v
        · rw [hv] at hP; cases hP
        · rw [hv] at hP
          dsimp only at hP
          rcases hs : spawnOf v with _ | sp
          · rw [hs] at hP; cases hP
          · rw [Option.bind_some, hs]
      have hm' : ctx ∈ (scan hist tok bal p b).stack.map (·.siteCtx) := by
        unfold scan
        rw [h1, hsite]
        exact hctx
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm'
      exact hbel x hx
    · obtain ⟨y, hy, hye⟩ := core_index hT hTi
      rw [hdrop] at hbel
      have hc := core_drop (i := i') hT
      have hself : y ∈ (scan hist tok bal p a).stack.drop (d + i') := by
        rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp hy).1, (List.getElem?_eq_some_iff.mp hy).2]
        exact List.mem_cons_self
      have hres' := hL.outermostLocked (d + i') y hy (by rw [site_of_core hye]; exact hpe)
        (by unfold MgrChild at hm ⊢; rw [sp_of_core hye]; exact hm) (fun z hz => by
          obtain ⟨x, hx, hxe⟩ := mem_of_core_map hc.symm hz
          rw [← siteCtx_of_core hxe]
          exact hbel x hx)
      rw [sp_of_core hye] at hres'
      exact hres'

/-! ## The configuration of a step outside manager segments -/

/-- **A step outside manager segments**: from a boundary `a` after the rooted place to the very next
place `b`, not reached by an undoing, not in `a`'s frame running as the manager. -/
structure OtherConfig (hist : History) (p a b : hist.Place) : Prop where
  covered : UnderManagerForks hist
  rooted : ManagerRooted hist p
  pa : p ≤ a
  boundary : Boundary hist p a
  next : b.val = a.val + 1
  notRestored : (hist.pt b).restored = false
  notSeg : ¬ SameManagerFrame hist a b

theorem OtherConfig.kept {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b) :
    (hist.pt a).kept = true := boundary_kept h.rooted h.boundary

theorem OtherConfig.pair {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b) :
    PairOK (hist.pt a) (hist.pt b) := point_pairs hist a b h.next

/-- A visit at `b` that does not start a frame lies in `a`'s frame; so in this configuration that
frame does not run as the manager. -/
theorem OtherConfig.not_manager_cont {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b)
    {v : Frame.Run.Visit} (hv : (hist.pt b).visit = some v) (hfs : v.frameStart = false) :
    RunsAs manager v.node.start.context = false := by
  cases hrun : RunsAs manager v.node.start.context with
  | false => rfl
  | true =>
    obtain ⟨hf, hp⟩ := h.pair.frame v hv hfs
    have hfb := (point_shape hist b).visitFrame v hv
    exact absurd ⟨v.node.start.context, hf ▸ hfb, hrun, hfb, hp⟩ h.notSeg

/-- **The manager's frames, from the history** (owed by the history side, from Jaune's
`KeptHistory.frames_entered` and the covered forks): a frame entered at a place from a rooted place
on and running as the manager is a `ManagerFrame` (it runs `managerCode` by `ManagerCodeStatement`;
it is entered fresh; its fork has no state gas). -/
def ManagerFramesStatement : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p j : hist.Place) (v : Frame.Run.Visit),
    ManagerRooted hist p → p ≤ j → (hist.pt j).visit = some v → v.frameStart = true →
    RunsAs manager v.node.start.context = true → ManagerFrame v.node

/-- A visit spawns only when its node is a call. -/
theorem isCallNode_of_spawn {v : Frame.Run.Visit} {sp : Spawn} (h : spawnOf v = some sp) :
    IsCallNode v.node = true := by
  unfold spawnOf at h
  unfold IsCallNode
  rcases hh : v.node.head with o | ⟨pc, s⟩ | ⟨f, res, pc, s⟩ | ⟨f, cr, raw, pc, s⟩ | ⟨f, res, o⟩ |
      ⟨f, cr, raw, o⟩ <;> first | rfl | (rw [hh] at h; cases h)

/-- **The visit at `b` spawns only in a frame not running as the manager.** -/
theorem OtherConfig.spawn_not_manager (hO : OwedFacts) (hMF : ManagerFramesStatement) {hist : History}
    {p a b : hist.Place} (h : OtherConfig hist p a b) {v : Frame.Run.Visit} {sp : Spawn}
    (hv : (hist.pt b).visit = some v) (hsp : spawnOf v = some sp) : RunsAs manager v.node.start.context = false := by
  cases hfs : v.frameStart with
  | false => exact h.not_manager_cont hv hfs
  | true =>
    cases hrun : RunsAs manager v.node.start.context with
    | false => rfl
    | true =>
      have hab : p ≤ b := by show p.val ≤ b.val; have : p.val ≤ a.val := h.pa; have := h.next; omega
      have hF := hMF hist h.covered p b v h.rooted hab hv hfs hrun
      have := hO.1.2.1 v.node hF
      rw [isCallNode_of_spawn hsp] at this
      cases this

/-- The entry an arrival opens is the visit's spawn, sited in the visit's frame. -/
theorem pushedOpen?_some {m tok : Address} {start : Nat} {s : Scan} {pt : Point} {T : List Open} {e : Open}
    (h : pushedOpen? m tok start s pt T = some e) :
    ∃ v sp, pt.visit = some v ∧ spawnOf v = some sp ∧ e.siteCtx = v.node.start.context ∧ e.sp = sp := by
  unfold pushedOpen? at h
  revert h
  rcases hv : pt.visit with _ | v
  · intro h; cases h
  · dsimp only
    rcases hs : spawnOf v with _ | sp
    · intro h; cases h
    · intro h
      cases h
      exact ⟨v, sp, rfl, hs, rfl, rfl⟩

/-- **What the arrival at `b` opens** in this configuration: an entry sited in a frame not running as
the manager, whose checkpoint is locked exactly when `b` is. -/
theorem OtherConfig.pushed (hO : OwedFacts) (hMF : ManagerFramesStatement) {hist : History} {p a b : hist.Place}
    (h : OtherConfig hist p a b) (hcb : ManagerCoded hist b) (tok : Address) (s : Scan) (T : List Open) (e : Open)
    (hP : pushedOpen? manager tok p.val s (hist.pt b) T = some e) :
    RunsAs manager e.siteCtx = false ∧ (Locked e.sp.child.checkpoint.world ↔ Locked (hist.world b)) := by
  obtain ⟨v, sp, hv, hsp, hctx, hesp⟩ := pushedOpen?_some hP
  have hrun := h.spawn_not_manager hO hMF hv hsp
  refine ⟨by rw [hctx]; exact hrun, ?_⟩
  have hw : hist.world b = v.node.start.state.world :=
    visit_world hist b.val (hist.pt b) v (getElem?_pt hist b) hv
  have hne : v.node.start.context.recipient ≠ manager := fun he => by
    unfold RunsAs at hrun; rw [he, beq_self_eq_true] at hrun; cases hrun
  have hp : v.node.start.state.world.state.Protected manager := by rw [← hw]; exact hcb.prot
  have hk := site_keeps manager hsp hne hp
  unfold Locked
  rw [hesp, hk.tload_eq, ← hw]

/-- What the arrival at `b` opens carries no transfer allowance. -/
theorem OtherConfig.pushedAllow (hO : OwedFacts) (hMF : ManagerFramesStatement) {hist : History}
    {p a b : hist.Place} (h : OtherConfig hist p a b) (tok : Address) (s : Scan) :
    pushedAllow manager tok p.val s (hist.pt b) = 0 := by
  rcases hv : (hist.pt b).visit with _ | v
  · unfold Blanc.Chain.pushedAllow; rw [hv]
  · rcases hsp : spawnOf v with _ | sp
    · unfold Blanc.Chain.pushedAllow; rw [hv]; dsimp only; rw [hsp]
    · exact pushedAllow_of_not_manager hv (h.spawn_not_manager hO hMF hv hsp)

/-! ## What the arrival at `b` drops -/

/-- **The markers at `a` carry nothing**: they were opened at `a` by its visit; a marker of a frame
running as the manager would put `b` in that frame (a call that finished at entry is followed by the
frame's next node), and a call after which the caller fails to resume is never kept. -/
theorem OtherConfig.markers {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b) (tok : Address)
    (bal : World → Nat) (c : Address) :
    gSum (pendingAmount c) ((scan hist tok bal p a).stack.takeWhile (·.sp.atEntry)) = 0 := by
  unfold gSum
  refine List.sum_eq_zero fun y hy => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hat, -, v, hv, hsp, hctx⟩ := scan_takeWhile_markers manager tok bal p.val hist a e he
  cases hrun : RunsAs manager v.node.start.context with
  | false => exact pendingAmount_of_not_manager (by rw [hctx]; exact hrun) c
  | true =>
    exfalso
    rcases atEntry_cases hsp hat with hst | hend
    · obtain ⟨v', hv', hfs'⟩ := h.pair.stays v hv hst
      obtain ⟨hfb, hpb⟩ := h.pair.frame v' hv' hfs'
      have hfa := (point_shape hist a).visitFrame v hv
      exact h.notSeg ⟨v.node.start.context, hfa, hrun, hfb.trans hfa, hpb⟩
    · rw [kept_not_endsOnCall hist a hv h.kept] at hend
      cases hend

/-- The first point of a history is a tip, which closes nothing. -/
theorem closes_zero {hist : History} {a : hist.Place} (h : a.val = 0) : (hist.pt a).closes = false := by
  have h1 : hist.points[0]? = some (tipPoint 0 hist.start.state) := by unfold History.points; rfl
  have h2 := getElem?_pt hist a
  rw [h, h1, Option.some.injEq] at h2
  rw [← h2]
  rfl

/-- **The entry a return boundary closes is its frame's call site**: at a kept place that closes,
every non-marker entry the arrival closed is sited in the frame the place lies in. -/
theorem closed_siteCtx {hist : History} {tok : Address} {bal : World → Nat} {p a : hist.Place}
    (hc : (hist.pt a).closes = true) (hk : (hist.pt a).kept = true) :
    ∀ x ∈ (scan hist tok bal p a).closed, x.sp.atEntry = false → (hist.pt a).frame = some x.siteCtx := by
  intro x hx hxa
  have hcf := (point_shape hist a).closesFrame hc
  cases hres : (hist.pt a).restored with
  | true =>
    obtain ⟨s0, w, f, cr, raw, pc, st, -, hvw, hhead, -, -, -, hof, -, e, T1, M1, e1, hstA, -, -, hclB, hM1, he1, -⟩ :=
      undo_scan manager tok bal p.val hist a hc hres hk
    unfold scan at hx
    rw [hclB] at hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [hM1 x hx] at hxa; cases hxa
    · rw [List.mem_singleton] at hx
      subst hx
      obtain ⟨h1, -, -, -⟩ := scan_frames manager tok bal p.val hist s0
      have hsp : spawnOf w = some ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩ := by
        unfold spawnOf; rw [hhead]
      have hsite : (hist.pt s0).openSites = w.node.start.context :: w.enclosing := by
        unfold Point.openSites
        rw [hvw, Option.bind_some, hsp]
        exact visit_point hist s0.val (hist.pt s0) w (getElem?_pt hist s0) hvw
      rw [hstA, hsite, List.map_cons, List.cons.injEq] at h1
      rw [hcf, hof, visit_point hist s0.val (hist.pt s0) w (getElem?_pt hist s0) hvw, siteCtx_of_core he1, h1.1]
      rfl
  | false =>
    have ha0 : a.val ≠ 0 := fun h => by rw [closes_zero h] at hc; cases hc
    let a' : hist.Place := ⟨a.val - 1, by have := a.isLt; omega⟩
    have hnx : a.val = a'.val + 1 := by show a.val = a.val - 1 + 1; omega
    obtain ⟨⟨v, hv, hsn⟩, hop⟩ := (point_pairs hist a' a hnx).exitOpens hc hk hres
    obtain ⟨h1, -, -, -⟩ := scan_frames manager tok bal p.val hist a'
    have hsites : (hist.pt a').openSites = (hist.pt a').openFrames.tail := by
      unfold Point.openSites
      rw [hv, Option.bind_some, hsn]
    have hnm : ∀ e ∈ (scan hist tok bal p a').stack, e.sp.atEntry = false := fun e he => by
      cases hat : e.sp.atEntry with
      | false => rfl
      | true =>
        obtain ⟨-, v', hv', hsp', -⟩ := scan_markers manager tok bal p.val hist a' e he hat
        rw [hv, Option.some.injEq] at hv'
        subst hv'
        rw [hsn] at hsp'
        cases hsp'
    have hva : (hist.pt a).visit = none := by
      cases hvv : (hist.pt a).visit with
      | none => rfl
      | some v0 => rw [(point_shape hist a).visitCloses v0 hvv] at hc; cases hc
    have hsa := scan_next hnx tok bal p
    rw [hsa] at hx
    rcases hst : (scan hist tok bal p a').stack with _ | ⟨e, T⟩
    · obtain ⟨d, T', -, -, hcl⟩ := arrive_core_suffix manager tok bal p.val (scan hist tok bal p a') (hist.pt a) hres
      obtain ⟨e0, he0, -⟩ := hcl x hx
      rw [hst] at he0
      cases he0
    · obtain ⟨M1, e1, T1, hM1, he1, -, -, hcl, -, -⟩ := arrive_exit_core manager tok bal p.val (M := [])
        (by rw [hst]; rfl) (fun _ h => (nomatch h)) (hnm e (by rw [hst]; exact List.mem_cons_self))
        (fun y hy => hnm y (by rw [hst]; exact List.mem_cons_of_mem _ hy)) hc hva
      rw [List.map_nil, List.map_eq_nil_iff] at hM1
      subst hM1
      rw [hcl, List.nil_append, List.mem_singleton] at hx
      subst hx
      unfold scan at hst
      rw [hst, hsites, List.map_cons] at h1
      rw [hcf, hop, ← h1, siteCtx_of_core he1]
      rfl

/-- **The non-marker entries closed at `a` carry nothing**: a return boundary at `a` whose resumed
frame runs as the manager would put `b` in that frame. -/
theorem OtherConfig.closed {hist : History} {p a b : hist.Place} (h : OtherConfig hist p a b) (tok : Address)
    (bal : World → Nat) (c : Address) :
    gSum (pendingAmount c) ((scan hist tok bal p a).closed.filter fun e => !e.sp.atEntry) = 0 := by
  cases hc : (hist.pt a).closes with
  | false => exact closedQuiet_of_not_closes c hc
  | true =>
    unfold gSum
    refine List.sum_eq_zero fun y hy => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have hxa : x.sp.atEntry = false := by
      have := (List.mem_filter.mp hx).2
      cases hat : x.sp.atEntry
      · rfl
      · rw [hat] at this; cases this
    have hfa := closed_siteCtx hc h.kept x (List.mem_of_mem_filter hx) hxa
    cases hrun : RunsAs manager x.siteCtx with
    | false => exact pendingAmount_of_not_manager hrun c
    | true =>
      exfalso
      obtain ⟨v', hv', hfs'⟩ := h.pair.closes hc h.kept
      obtain ⟨hfb, hpb⟩ := h.pair.frame v' hv' hfs'
      exact h.notSeg ⟨x.siteCtx, hfa, hrun, hfb.trans hfa, hpb⟩

/-- **What the arrival at `b` drops and opens carries nothing**, in this configuration. -/
theorem OtherConfig.dropsQuiet (hO : OwedFacts) (hMF : ManagerFramesStatement) {hist : History}
    {p a b : hist.Place} (h : OtherConfig hist p a b) (tok : Address) (bal : World → Nat) (c : Address) :
    DropsQuiet hist tok bal p a b c where
  markers := h.markers tok bal c
  closed := h.closed tok bal c
  pushed := fun T => by
    rcases hP : pushedOpen? manager tok p.val (scan hist tok bal p a) (hist.pt b) T with _ | e
    · rfl
    · obtain ⟨v, sp, hv, hsp, hctx, -⟩ := pushedOpen?_some hP
      exact pendingAmount_of_not_manager (by rw [hctx]; exact h.spawn_not_manager hO hMF hv hsp) c

end Blanc.V4.Proof
