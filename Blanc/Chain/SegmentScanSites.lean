import Blanc.Chain.ScanUndoPlaces
import Blanc.Chain.PointPairs

/-! The concrete scan entry opened by a visit that spawns a child. -/

namespace Blanc.Chain

open Jaune

/-- At a spawning visit the new entry is first and no entry below it is a marker. -/
theorem scan_visit_spawn {hist : History} {j : hist.Place} {v : Frame.Run.Visit} {sp : Spawn}
    (hv : (hist.pt j).visit = some v) (hsp : spawnOf v = some sp)
    (m tok : Address) (bal : World → Nat) (start : Nat) :
    ∃ e T, (scanAt m tok bal start hist.points j.val).stack = e :: T ∧
      e.site = j.val ∧ e.siteCtx = v.node.start.context ∧ e.sp = sp ∧
      ∀ x ∈ T, x.sp.atEntry = false := by
  obtain ⟨M, T, hs, hM, hT⟩ := scan_split m tok bal start hist j.val
  have hclose := (point_shape hist j).visitCloses v hv
  obtain ⟨_, T', _, _, hT', _, _, hs'⟩ := arrive_visit_core m tok bal start
    (s := scanBefore m tok bal start hist.points j.val) hs hM hT hclose hv
  rw [hsp] at hs'
  have hpos := scanBefore_pos m tok bal start hist.points j.val (Nat.le_of_lt j.isLt)
  rw [scanAt_succ _ _ _ _ _ _ _ (getElem?_pt hist j)]
  exact ⟨_, T', hs', hpos, rfl, rfl, hT'⟩

/-- A marker opened by one visit is closed at the next visit, retaining its core. -/
theorem scan_marker_closed_next {hist : History} {a b : hist.Place} {v : Frame.Run.Visit} {sp : Spawn}
    (hnx : b.val = a.val + 1) (hv : (hist.pt a).visit = some v) (hsp : spawnOf v = some sp)
    (hmarker : sp.atEntry = true) {w : Frame.Run.Visit} (hw : (hist.pt b).visit = some w)
    (m tok : Address) (bal : World → Nat) (start : Nat) :
    ∃ e, e ∈ (scanAt m tok bal start hist.points b.val).closed ∧ e.site = a.val ∧
      e.siteCtx = v.node.start.context ∧ e.sp = sp := by
  obtain ⟨e, T, hstack, hsite, hctx, heSp, hT⟩ := scan_visit_spawn hv hsp m tok bal start
  have hbefore : scanBefore m tok bal start hist.points b.val = scanAt m tok bal start hist.points a.val := by
    rw [hnx, scanBefore_succ]
  have hes : e.sp.atEntry = true := heSp ▸ hmarker
  have hM : ∀ x ∈ [e], x.sp.atEntry = true := fun x hx => (List.mem_singleton.mp hx).symm ▸ hes
  have hs : (scanBefore m tok bal start hist.points b.val).stack = [e] ++ T := by rw [hbefore]; exact hstack
  obtain ⟨M', _, hm, _, _, hc, _, _⟩ := arrive_visit_core m tok bal start hs hM hT
    ((point_shape hist b).visitCloses w hw) hw
  have hmem : e.core ∈ M'.map Open.core := by rw [hm]; exact List.mem_map_of_mem List.mem_cons_self
  obtain ⟨e', he', hcore⟩ := List.mem_map.mp hmem
  rw [scanAt_succ _ _ _ _ _ _ _ (getElem?_pt hist b), hc]
  exact ⟨e', he', (congrArg Open.site hcore).trans hsite,
    (congrArg Open.siteCtx hcore).trans hctx, (congrArg Open.sp hcore).trans heSp⟩

end Blanc.Chain
