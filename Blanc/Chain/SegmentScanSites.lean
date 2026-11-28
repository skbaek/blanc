import Blanc.Chain.ScanUndoPlaces
import Blanc.Chain.PointPairs
import Blanc.Chain.ScanStep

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

/-- Across a non-restored interval with quiet visits in its interior, the last site adds its new
entry above a suffix of the original stack, with the retained cores unchanged. -/
theorem scan_interval_core_suffix {hist : History} {a b : hist.Place} (hab : a < b)
    (m tok : Address) (bal : World → Nat) (start : Nat)
    (hclear : ∀ j : hist.Place, a < j → j ≤ b → (hist.pt j).restored = false)
    (hquiet : ∀ j : hist.Place, a < j → j < b → ∃ v, (hist.pt j).visit = some v ∧ spawnOf v = none) :
    ∃ d T, (scanAt m tok bal start hist.points b.val).stack =
        (pushedOpen? m tok start (scanBefore m tok bal start hist.points b.val) (hist.pt b) T).toList ++ T ∧
      T.map Open.core = ((scanAt m tok bal start hist.points a.val).stack.map Open.core).drop d := by
  let r : hist.Place := ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
  have hnx : b.val = r.val + 1 := by
    have h : a.val < b.val := hab
    dsimp only [r]
    omega
  have har : a ≤ r := by
    have h : a.val < b.val := hab
    change a.val ≤ r.val
    omega
  have hrb : r < b := by change r.val < b.val; omega
  let pre := scanBefore m tok bal start hist.points b.val
  have hpre : pre = scanAt m tok bal start hist.points r.val := by
    dsimp only [pre]
    rw [hnx, scanBefore_succ]
  obtain ⟨d, T, hs, hT, _⟩ := arrive_core_suffix m tok bal start pre (hist.pt b) (hclear b hab (le_refl _))
  have hscan : scanAt m tok bal start hist.points b.val = arrive m tok bal start pre (hist.pt b) :=
    scanAt_succ _ _ _ _ _ _ _ (getElem?_pt hist b)
  rw [← hscan] at hs
  rw [hpre] at hT
  rcases eq_or_lt_of_le har with rfl | har
  · exact ⟨d, T, hs, hT⟩
  obtain ⟨d', T', hs', hT'⟩ := scan_interval_core_suffix har m tok bal start
    (fun j haj hjr => hclear j haj (le_trans hjr (le_of_lt hrb)))
    (fun j haj hjr => hquiet j haj (lt_trans hjr hrb))
  obtain ⟨v, hv, hvS⟩ := hquiet r har hrb
  unfold pushedOpen? at hs'
  rw [hv] at hs'
  dsimp only at hs'
  rw [hvS, Option.toList_none, List.nil_append] at hs'
  rw [hs', hT', List.drop_drop] at hT
  exact ⟨d' + d, T, hs, hT⟩
termination_by b.val

end Blanc.Chain
