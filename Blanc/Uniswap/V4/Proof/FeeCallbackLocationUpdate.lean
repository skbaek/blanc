import Blanc.Uniswap.V4.Proof.FeeCallbackLocationSpine
import Blanc.Lift.Store

/-! The frozen update index reads the world of the Interface's update node. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

private theorem immediate_next_world {hist : History} {site : hist.Place} {v : Frame.Run.Visit}
    {n : Frame.Run.Node} (hv : (hist.pt site).visit = some v)
    (hn : v.node.parentNext = some n) (hr : IsRanCall v.node = false) :
    ∃ next : hist.Place, next.val = site.val + 1 ∧ (hist.pt next).world = n.start.state.world ∧
      (hist.pt next).kept = (hist.pt site).kept ∧ (hist.pt next).path = (hist.pt site).path ∧
      ∃ u, (hist.pt next).visit = some u ∧ u.frameStart = false := by
  obtain ⟨entry, w, d, hloc, he, hs, i, hnode, hoff, _⟩ := visit_on_spine hist site v hv
  have nextSpine : (Frame.Run.spine w.node.run)[i + 1]? = some n := by
    rw [← List.getElem?_drop, ← spine_drop w.node.run i v.node hnode,
      Blanc.Lift.spine_of_parentNext_some hn, List.getElem?_cons_succ]
    exact spine_zero n.run
  obtain ⟨len, placed, following⟩ := spine_bridge hist entry.val (hist.pt entry) w
    (getElem?_pt hist entry) he hs
  have pos : i + 1 < (spinePos w.node.run).length := by
    rw [len]
    exact (List.getElem?_eq_some_iff.mp nextSpine).1
  let d' := (spinePos w.node.run)[i + 1]
  have hoff' : (spinePos w.node.run)[i + 1]? = some d' := List.getElem?_eq_getElem pos
  have hsucc := (following i v.node n d d' hnode nextSpine hoff hoff').1 hr
  obtain ⟨pt, hat, hvnext, hworld, _, hpnext, hkept, _, _, _⟩ := placed (i + 1) n d' nextSpine hoff'
  obtain ⟨ptSite, atSite, _, _, _, hpathSite, hkeepSite, _, _, _⟩ := placed i v.node d hnode hoff
  rw [hloc, getElem?_pt hist site, Option.some.injEq] at atSite
  have keepEq : pt.kept = (hist.pt site).kept := hkept.trans (atSite ▸ hkeepSite.symm)
  have pathEq : pt.path = (hist.pt site).path := hpnext.trans (atSite ▸ hpathSite.symm)
  have bound := (List.getElem?_eq_some_iff.mp hat).1
  have hpt := pt_of_getElem? hat bound
  refine ⟨⟨_, bound⟩, ?_, hpt ▸ hworld, hpt ▸ keepEq, hpt ▸ pathEq,
    ⟨_, hpt ▸ hvnext, ?_⟩⟩
  · change entry.val + d' = site.val + 1
    rw [hsucc, ← hloc, Nat.add_assoc]
  · simp only [spineVisit, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]

private theorem not_ran_of_not_call {n : Frame.Run.Node} (h : IsCallNode n = false) :
    IsRanCall n = false := by
  cases hr : IsRanCall n with
  | false => rfl
  | true =>
    obtain ⟨_, _, _, _, _, hh⟩ := isRanCall_head hr
    rw [IsCallNode, hh] at h
    cases h

private theorem not_ran_of_at_entry {v : Frame.Run.Visit} {sp : Spawn}
    (hspawn : spawnOf v = some sp) (hat : sp.atEntry = true) : IsRanCall v.node = false := by
  cases hr : IsRanCall v.node with
  | false => rfl
  | true =>
    obtain ⟨_, _, _, _, _, hh⟩ := isRanCall_head hr
    rw [spawnOf, hh] at hspawn
    cases hspawn
    cases hat

private theorem window_first {hist : History} {entry q : hist.Place} {path : List Nat}
    (hq : q.val = entry.val + 1) (hp : (hist.pt q).path = some path) :
    (hist.pt q, q.val) ∈ frameWindow hist.points entry.val path := by
  apply List.mem_of_getElem? (i := 0)
  unfold frameWindow
  rw [← List.head?_eq_getElem?, List.head?_takeWhile, List.head?_eq_getElem?, List.getElem?_drop,
    Nat.add_zero, List.getElem?_zipIdx, Nat.zero_add, ← hq, getElem?_pt, Option.map_some]
  have hself : path.isPrefixOf path = true := List.isPrefixOf_iff_prefix.mpr List.prefix_rfl
  simp only [Option.filter_some, hp, hself, ↓reduceIte]

/-- The frozen history update index is a real point holding the update node's starting world. -/
theorem updatePlace_located_of_updateNode {hist : History} {entry : hist.Place} {v : Frame.Run.Visit}
    {sel : Nat} {n : Frame.Run.Node}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hk : v.kept = true) (hroot : (hist.pt entry).rootCommits = true)
    (hquiet : IsCallNode v.node = false)
    (hu : updateNode v.node sel = some n) :
    ∃ q : hist.Place, q.val = updatePlace hist.points entry.val v.path sel ∧
      (hist.pt q).world = n.start.state.world ∧ (hist.pt q).kept = true ∧
      (hist.pt q).path = some v.path ∧ (hist.pt q, q.val) ∈ frameWindow hist.points entry.val v.path ∧
      ((hist.pt q).closes = true ∨ ∃ w, (hist.pt q).visit = some w ∧ w.frameStart = false) := by
  cases hb : beforeCall v.node sel with
  | none =>
    have hn : v.node.parentNext = some n := by simpa only [updateNode, hb] using hu
    have hspawn := beforeSpawn_of_history hv hstart hquiet sel
    rw [beforeSpawn, hb, Option.bind_none] at hspawn
    have hcallback : beforeCallback hist.points entry.val v.path sel = none := by
      cases hc : beforeCallback hist.points entry.val v.path sel with
      | none => rfl
      | some pair => rw [hc, Option.map_some] at hspawn; cases hspawn
    obtain ⟨q, hq, hworld, hkept, hp, hnext⟩ := immediate_next_world hv hn (not_ran_of_not_call hquiet)
    rw [(point_shape hist entry).visitKept v hv, hk, hroot] at hkept
    rw [(visit_frame hist entry.val (hist.pt entry) v (getElem?_pt hist entry) hv).2.1] at hp
    exact ⟨q, by rw [updatePlace, hcallback]; exact hq, hworld, hkept, hp, window_first hq hp, .inr hnext⟩
  | some callee =>
    have hn : callee.parentNext = some n := by simpa only [updateNode, hb] using hu
    cases hf : firstCall hist.points entry.val v.path with
    | none =>
      rw [beforeCall, firstCallNode_of_history hv hstart hquiet, hf] at hb
      cases hb
    | some pair =>
      obtain ⟨site, caller, sp, rfl, hvisit, hpath, hspawn, hkept, hsite⟩ :=
        firstCall_at_entry hv hstart hk hroot hf
      have hcall := beforeCall_of_history_site hv hstart hquiet hf hvisit hspawn (sel := sel)
      rw [hb] at hcall
      have hsel : calldataSelector sp.child.message.context.calldata = sel := by
        by_contra hne
        rw [ite_eq_right hne] at hcall
        cases hcall
      rw [ite_eq_left hsel, Option.some.injEq] at hcall
      subst callee
      have hcallback : beforeCallback hist.points entry.val v.path sel =
          some (sp, returnPlace hist.points entry.val v.path site.val sp) := by
        unfold beforeCallback
        rw [hf]
        change (match (hist.pt site).visit.bind spawnOf with
          | some s => if calldataSelector s.child.message.context.calldata = sel then
              some (s, returnPlace hist.points entry.val v.path site.val s) else none
          | none => none) = _
        rw [hvisit, Option.bind_some, hspawn]
        change (if calldataSelector sp.child.message.context.calldata = sel then
          some (sp, returnPlace hist.points entry.val v.path site.val sp) else none) = _
        rw [ite_eq_left hsel]
      simp only [updatePlace, hcallback]
      cases hat : sp.atEntry with
      | true =>
        obtain ⟨q, hq, hworld, hkeepQ, hpathQ, hnext⟩ :=
          immediate_next_world hvisit hn (not_ran_of_at_entry hspawn hat)
        rw [(visit_frame hist site.val (hist.pt site) caller (getElem?_pt hist site) hvisit).2.1, hpath] at hpathQ
        have hlt : site < q := by
          change site.val < q.val
          omega
        have hwindow := frameWindow_extend hsite hlt (fun j hj₁ hj₂ => by
          have hlow : site.val < j.val := hj₁
          have hhi : j.val ≤ q.val := hj₂
          have eq : j = q := Fin.ext (by omega)
          subst j
          exact ⟨v.path, hpathQ, List.prefix_rfl⟩)
        exact ⟨q, by rw [returnPlace, hat, ite_eq_left rfl]; exact hq,
          hworld, hkeepQ.trans hkept, hpathQ, hwindow, .inr hnext⟩
      | false =>
        rw [← hpath] at hsite ⊢
        obtain ⟨q, hq, hclose, hkeepQ, hpathQ, hwindow, hworld⟩ :=
          ran_callback_return_located hsite hvisit hkept hspawn hat
        exact ⟨q, hq, hworld n hn, hkeepQ, hpathQ, hwindow, .inl hclose⟩

/-- The frozen update index is a kept place with the update node's world. -/
theorem updatePlace_world_kept_of_updateNode {hist : History} {entry : hist.Place} {v : Frame.Run.Visit}
    {sel : Nat} {n : Frame.Run.Node}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hk : v.kept = true) (hroot : (hist.pt entry).rootCommits = true)
    (hquiet : IsCallNode v.node = false) (hu : updateNode v.node sel = some n) :
    ∃ q : hist.Place, q.val = updatePlace hist.points entry.val v.path sel ∧
      (hist.pt q).world = n.start.state.world ∧ (hist.pt q).kept = true := by
  obtain ⟨q, hq, hworld, hkeep, _, _, _⟩ := updatePlace_located_of_updateNode hv hstart hk hroot hquiet hu
  exact ⟨q, hq, hworld, hkeep⟩

/-- The world correspondence at the frozen update index. -/
theorem updatePlace_world_of_updateNode {hist : History} {entry : hist.Place} {v : Frame.Run.Visit}
    {sel : Nat} {n : Frame.Run.Node}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hk : v.kept = true) (hroot : (hist.pt entry).rootCommits = true)
    (hquiet : IsCallNode v.node = false) (hu : updateNode v.node sel = some n) :
    ∃ q : hist.Place, q.val = updatePlace hist.points entry.val v.path sel ∧
      (hist.pt q).world = n.start.state.world := by
  obtain ⟨q, hq, hworld, _⟩ := updatePlace_world_kept_of_updateNode hv hstart hk hroot hquiet hu
  exact ⟨q, hq, hworld⟩

/-- In a deployed manager frame, the source code of the entry discharges the quiet-step condition. -/
theorem manager_updatePlace_world_of_updateNode {hist : History} {entry : hist.Place}
    {v : Frame.Run.Visit} {sel : Nat} {n : Frame.Run.Node}
    (hv : (hist.pt entry).visit = some v) (hstart : v.frameStart = true)
    (hk : v.kept = true) (hroot : (hist.pt entry).rootCommits = true)
    (hmanager : ManagerFrame v.node) (hu : updateNode v.node sel = some n) :
    ∃ q : hist.Place, q.val = updatePlace hist.points entry.val v.path sel ∧
      (hist.pt q).world = n.start.state.world :=
  updatePlace_world_of_updateNode hv hstart hk hroot
    (Blanc.Lift.UniswapV4.PoolManager.managerFrame_entry_not_call hmanager) hu

end Blanc.V4.Proof
