import Blanc.Chain.CodeKeeps
import Blanc.Uniswap.V4.Proof.SegmentAssemblyValue

/-! The scan's lock facts at the end of a manager segment. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-- At a site's own boundary, entries before its incoming call are markers. A frame entered
directly by the root has no incoming call and only markers may be present. -/
def EnclosingCall (F : Frame.Run.Node) (stack : List Open) : Prop :=
  (∀ e ∈ stack, e.sp.atEntry = true) ∨
    ∃ (marks : List Open) (incoming : Open) (tail : List Open),
      stack = marks ++ incoming :: tail ∧ (∀ e ∈ marks, e.sp.atEntry = true) ∧
      incoming.sp.atEntry = false ∧ enter incoming.sp.child = .run F.start

/-- A nested call's checkpoint and the entered frame agree on the lock word. -/
private theorem locked_checkpoint_of_enter {child : Frame} {r : Frame.Running}
    (h : enter child = .run r) (hl : Locked r.state.world) : Locked child.checkpoint.world := by
  have htrans := (transfer_protectedKept (enter_world (Or.inl ⟨r, h, rfl⟩))).1
  have hsetup : child.enteredWorld.transientStorage = child.checkpoint.world.transientStorage := by
    unfold Frame.enteredWorld
    cases child.message.kind <;> rfl
  unfold Locked tload at hl ⊢
  rw [htrans, hsetup] at hl
  exact hl

/-- When the frame entered locked, its enclosing stack has no pending amount. -/
private theorem enclosing_pending_of_locked {hist : History} {tok : Address} {bal : World → Nat}
    {p a : hist.Place} {F : Frame.Run.Node} (locks : StackLocks hist tok bal p a)
    (caller : EnclosingCall F (scan hist tok bal p a).stack) (run : RunsAs manager F.start.context = true)
    (hl : Locked F.start.state.world)
    (e : Open) (he : e ∈ (scan hist tok bal p a).stack) (hm : e.sp.atEntry = false) (c : Address) :
    pendingAmount c e = 0 := by
  rcases caller with marks | ⟨M, incoming, T, hs, hM, _, hent⟩
  · rw [marks e he] at hm
    cases hm
  have hctx := Frame.enter_run_context hent
  have hchild : MgrChild incoming := by
    unfold MgrChild
    rw [← hctx]
    exact run
  have hlocked : MgrChildLocked incoming := ⟨hchild, locked_checkpoint_of_enter hent hl⟩
  have hi : (scan hist tok bal p a).stack[M.length]? = some incoming := by
    rw [hs, List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have htail : e ∈ (scan hist tok bal p a).stack.drop M.length := by
    rw [hs] at he ⊢
    rw [List.drop_left]
    rcases List.mem_append.mp he with left | right
    · rw [hM e left] at hm
      cases hm
    · exact right
  exact locks.belowLocked M.length incoming hi hlocked e htail c

/-- A newly opened child running as the manager was entered locked only if the site is locked. -/
private theorem manager_child_site_locked {hist : History} {b : hist.Place} {w : Frame.Run.Visit} {sp : Spawn}
    (hv : (hist.pt b).visit = some w) (hsp : spawnOf w = some sp) (hcode : ManagerCoded hist b)
    (hchild : RunsAs manager sp.child.message.context = true) (hl : Locked sp.child.checkpoint.world) :
    Locked (hist.world b) := by
  have hw : hist.world b = w.node.start.state.world := visit_world hist b.val (hist.pt b) w (getElem?_pt hist b) hv
  obtain ⟨pend, pc, hs⟩ := spawnOf_step hsp
  have hc : (w.node.start.state.world.state.get manager).code.size ≠ 0 := by rw [← hw]; exact hcode.size_ne
  have hkind := (create_recipient_ne hs hc).resolve_right (fun hn => hn (beq_iff_eq.mp hchild))
  have hcp := (checkpoint_call_world hs hkind).2
  unfold Locked tload at hl ⊢
  rw [hw, ← hcp]
  exact hl

/-- Fields (ii) and (iii) at a retained index read only the cores in its suffix. -/
private theorem retained_lock_facts {hist : History} {tok : Address} {bal : World → Nat} {p a : hist.Place}
    (hL : StackLocks hist tok bal p a) {T : List Open} {d i : Nat} {e : Open}
    (hT : T.map Open.core = ((scan hist tok bal p a).stack.map Open.core).drop d) (hi : T[i]? = some e) :
    (MgrChildLocked e → ∀ x ∈ T.drop i, ∀ c, pendingAmount c x = 0) ∧
      (p.val ≤ e.site → MgrChild e → (∀ x ∈ T.drop i, RunsAs manager x.siteCtx = false) →
        Locked e.sp.child.checkpoint.world) := by
  obtain ⟨y, hy, he⟩ := core_index hT hi
  have hdrop := core_drop (i := i) hT
  constructor
  · intro hl x hx c
    have hyl : MgrChildLocked y := by unfold MgrChildLocked MgrChild at hl ⊢; rw [sp_of_core he]; exact hl
    obtain ⟨z, hz, hzx⟩ := mem_of_core_map hdrop hx
    rw [pendingAmount_core hzx.symm]
    exact hL.belowLocked (d + i) y hy hyl z hz c
  · intro hp hm hall
    have hlock := hL.outermostLocked (d + i) y hy (by rw [site_of_core he]; exact hp)
      (by unfold MgrChild at hm ⊢; rw [sp_of_core he]; exact hm) (fun z hz => by
        obtain ⟨x, hx, hxe⟩ := mem_of_core_map hdrop.symm hz
        rw [← siteCtx_of_core hxe]
        exact hall x hx)
    rw [sp_of_core he] at hlock
    exact hlock

private theorem opened_or_retained_index {P : Option Open} {T : List Open} {i : Nat} {e : Open}
    (he : (P.toList ++ T)[i]? = some e) :
    P = some e ∨ ∃ j, T[j]? = some e ∧ (P.toList ++ T).drop i = T.drop j := by
  cases P with
  | none => exact Or.inr ⟨i, he, rfl⟩
  | some opened =>
    cases i with
    | zero =>
      simp only [Option.toList_some, List.singleton_append, List.getElem?_cons_zero, Option.some.injEq] at he
      rw [he]
      exact Or.inl rfl
    | succ i => exact Or.inr ⟨i, he, rfl⟩

/-- Every lock field follows from the actual segment endpoint, the initial stack facts, and the
identity of the current frame's incoming call. Only relock uses that incoming call. -/
theorem LocatedSegment.endpointStackLocks_of_caller {hist : History} {p a b entry : hist.Place}
    {v : Frame.Run.Visit} {prev : Option Frame.Run.Node} {n m : Frame.Run.Node}
    {tok : Address} {bal : World → Nat} {S : List Bytes} {G G' : Ghost}
    (h : LocatedSegment hist p a b entry v prev n m) (hab : a < b)
    (effect : SegmentEffectStatic v.node S prev n m G G') (locks : StackLocks hist tok bal p a)
    (caller : EnclosingCall v.node (scan hist tok bal p a).stack) (code : ManagerCoded hist b) :
    StackLocks hist tok bal p b := by
  obtain ⟨w, hv, _, hctx, hspawn⟩ := h.endVisit hab
  have run : RunsAs manager w.node.start.context = true := by rw [hctx]; exact h.runsAs
  obtain ⟨d, T, hstack, hT⟩ := h.coreSuffix hab tok bal
  let P := pushedOpen? manager tok p.val (scanBefore manager tok bal p.val hist.points b.val) (hist.pt b) T
  change (scan hist tok bal p b).stack = P.toList ++ T at hstack
  have newSpawn {e : Open} (he : P = some e) :
      spawnOf w = some e.sp ∧ e.siteCtx = v.node.start.context := by
    obtain ⟨w', sp, hw', hsp, hc', hs'⟩ := pushedOpen?_some he
    have eq := Option.some.inj (hw'.symm.trans hv)
    subst w'
    exact ⟨hs'.symm ▸ hsp, hc'.trans hctx⟩
  have noMarker (e : Open) (he : e ∈ T) : e.sp.atEntry = false := by
    cases hp : P with
    | some e' =>
      have htail := (scan_frames manager tok bal p.val hist b).2.1
      change ∀ x ∈ (scan hist tok bal p b).stack.tail, x.sp.atEntry = false at htail
      rw [hstack, hp, Option.toList_some, List.singleton_append, List.tail_cons] at htail
      exact htail e he
    | none =>
      have hs : spawnOf w = none := by
        dsimp only [P, pushedOpen?] at hp
        rw [hv] at hp
        dsimp only at hp
        cases hsp : spawnOf w with
        | none => rfl
        | some sp => rw [hsp] at hp; cases hp
      apply Bool.eq_false_iff.mpr
      intro hm
      have hmem : e ∈ (scan hist tok bal p b).stack := by
        rw [hstack, hp, Option.toList_none, List.nil_append]
        exact he
      obtain ⟨_, w', hv', hsp, _⟩ := scan_markers manager tok bal p.val hist b e hmem hm
      have eq := Option.some.inj (hv'.symm.trans hv)
      subst w'
      rw [hs] at hsp
      cases hsp
  have hcounted : counted (scan hist tok bal p b) = (scan hist tok bal p b).stack := by
    have hc : (scan hist tok bal p b).closed.filter (fun e => !e.sp.atEntry) = [] := by
      unfold scan
      rw [scanAt_succ _ _ _ _ _ _ _ (getElem?_pt hist b)]
      exact arrive_closed_filter _ _ _ _ _ _ ((point_shape hist b).visitCloses w hv)
    unfold counted
    rw [hc, List.append_nil]
  have pendingEnd (hl : Locked (hist.world b)) (e : Open) (he : e ∈ (scan hist tok bal p b).stack)
      (c : Address) : pendingAmount c e = 0 := by
    have hlm : Locked (nodeWorldN m) := h.link.worldB ▸ hl
    rw [hstack] at he
    rcases List.mem_append.mp he with eNew | eOld
    · have eh : P = some e := by
        cases hp : P with
        | none => rw [hp] at eNew; cases eNew
        | some x => rw [hp, Option.toList_some, List.mem_singleton] at eNew; rw [eNew]
      obtain ⟨hsp, hc⟩ := newSpawn eh
      have hnew := effect.hookUnlocked c
      have hpe : pendingOf c v.node.start.context (nodeSpawn m) = pendingAmount c e := by
        rw [← hspawn, hsp]
        unfold pendingOf pendingAmount
        rw [hc]
      rw [hpe] at hnew
      exact Classical.byContradiction fun hn => hnew hn hlm
    · obtain ⟨e', he', hcore⟩ := mem_of_core_map (core_drop (i := 0) hT) eOld
      rw [pendingAmount_core hcore.symm]
      have horig := List.mem_of_mem_drop he'
      by_cases hla : Locked (hist.world a)
      · exact locks.lockedPending hla e' (List.mem_append_left _ horig) c
      · have hun : Unlocked (nodeWorldN n) := by
          rw [← h.link.worldA]
          exact hla
        have hmark : e'.sp.atEntry = false := by rw [sp_of_core hcore]; exact noMarker e eOld
        exact enclosing_pending_of_locked locks caller h.runsAs (effect.relock hun hlm).1 e' horig hmark c
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hcounted]
    exact pendingEnd
  · intro i e he hl x hx c
    rw [hstack] at he hx
    rcases opened_or_retained_index he with opened | ⟨j, hj, hdrop⟩
    · obtain ⟨hsp, _⟩ := newSpawn opened
      have hlocked := manager_child_site_locked hv hsp code hl.1 hl.2
      apply pendingEnd hlocked x _ c
      rw [hstack]
      exact List.mem_of_mem_drop hx
    · exact (retained_lock_facts locks hT hj).1 hl x (hdrop ▸ hx) c
  · intro hnone
    have hmem : w.node.start.context ∈ (hist.pt b).openFrames := by
      rw [visit_point hist b.val (hist.pt b) w (getElem?_pt hist b) hv]
      exact List.mem_cons_self
    exact False.elim (Bool.false_ne_true ((hnone _ hmem).symm.trans run))
  · intro i e he hp hm hall
    have hself : e ∈ ((scan hist tok bal p b).stack.drop i) := by
      rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.mp he).1,
        (List.getElem?_eq_some_iff.mp he).2]
      exact List.mem_cons_self
    rw [hstack] at he hall
    rcases opened_or_retained_index he with opened | ⟨j, hj, hdrop⟩
    · obtain ⟨_, hc⟩ := newSpawn opened
      have hfalse := hall e (hstack ▸ hself)
      rw [hc, h.runsAs] at hfalse
      cases hfalse
    · exact (retained_lock_facts locks hT hj).2 hp hm (hdrop ▸ hall)

end Blanc.V4.Proof
