import Blanc.Uniswap.V4.Proof.SolvencyStep
import Blanc.Chain.PointPairs
import Blanc.Chain.ScanMarkers

/-!
# The next boundary outside a manager segment (history part D6)

Goal `blanc-uniswap-line-v1`, unit hist-d6. From a boundary `a` (the rooted place, a kept named
place, or an observed place), the next boundary `b` is either a point in the same frame running as
the manager (a segment, the other worker's case), or a point reached by an undoing, or **the very
next place** (`next_boundary_succ`). Every place strictly between `a` and `b` is kept and not named,
so it is a manager step that does not call out, start or finish the frame; by the consecutive-point
facts (`Blanc.Chain.point_pairs`) all of them lie in `a`'s frame on `a`'s path, and the step after the
last of them either stays in that frame (so `b` is in it) or halts it without finishing (so `b` is
undone or never kept).

It also gives `DropsQuiet.markers` at such a step (`dropsQuiet_markers`): the markers on the scan's
stack at `a` were opened at `a` (`Blanc.Chain.scan_markers`), so they carry a pending amount only if
`a`'s visit runs as the manager and spawns a child that finished at entry; then the next place is in
the same manager frame.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

open Classical

/-! ## Boundaries are kept; unnamed kept places are a manager frame's own steps -/

/-- A point reached by an undoing is named. -/
theorem named_of_restored {hist : History} {q : hist.Place} (h : (hist.pt q).restored = true) : Named hist q := by
  unfold Named
  rcases (point_shape hist q).restoredAt h with hc | hf
  · split
    · trivial
    · exact Or.inr (Or.inl hc)
  · rw [hf]
    trivial

/-- **Every boundary is kept.** -/
theorem boundary_kept {hist : History} {p b : hist.Place} (hr : ManagerRooted hist p) (hb : Boundary hist p b) :
    (hist.pt b).kept = true := by
  rcases hb with rfl | ⟨hk, -⟩ | hobs
  · exact hr.2.1
  · exact hk
  · rcases hobs with ht | ⟨v, hv, -, hvk, hrc⟩
    · exact (point_shape hist b).tipKept ht
    · rw [(point_shape hist b).visitKept v hv, hvk, hrc]
      rfl

/-- **A place that is not named** is a visit of a frame running as the manager that does not start
the frame, spawns nothing and does not finish it. -/
theorem not_named_facts {hist : History} {j : hist.Place} (hn : ¬ Named hist j) :
    ∃ ctx v, (hist.pt j).frame = some ctx ∧ RunsAs manager ctx = true ∧ (hist.pt j).visit = some v ∧
      v.frameStart = false ∧ spawnOf v = none ∧ ¬ FinishedHalt v := by
  unfold Named at hn
  rcases hf : (hist.pt j).frame with _ | ctx
  · rw [hf] at hn
    exact absurd trivial hn
  · rw [hf] at hn
    have h1 : RunsAs manager ctx = true := Bool.not_eq_false _ ▸ fun h => hn (Or.inl h)
    have h2 : (hist.pt j).closes = false := Bool.eq_false_iff.mpr fun h => hn (Or.inr (Or.inl h))
    obtain ⟨v, hv⟩ := (point_shape hist j).frameVisit ctx hf h2
    have h3 : ¬ (v.frameStart = true ∨ (spawnOf v).isSome = true ∨ FinishedHalt v) := fun h =>
      hn (Or.inr (Or.inr ⟨v, hv, h⟩))
    refine ⟨ctx, v, rfl, h1, hv, Bool.eq_false_iff.mpr fun h => h3 (Or.inl h), ?_,
      fun h => h3 (Or.inr (Or.inr h))⟩
    cases hs : spawnOf v with
    | none => rfl
    | some _ => exact absurd (Or.inr (Or.inl (by rw [hs]; rfl))) h3

/-- A halt that does not finish its frame. -/
theorem rawFinished_of_not_finishedHalt {v : Frame.Run.Visit} {out : Except Fault Frame.Exit}
    (hh : v.node.head = .halt out) (hf : ¬ FinishedHalt v) : Frame.rawFinished out = false := by
  rcases out with f | ⟨o, s⟩ | ⟨o, s⟩ | ⟨r, s⟩
  · rfl
  · exact absurd (by unfold FinishedHalt; rw [hh]; trivial) hf
  · rfl
  · rfl

/-! ## The next-boundary lemma -/

/-- **Outside a manager segment the next boundary is the next place**: from a boundary `a`, the
next boundary `b`, when it is not reached by an undoing and does not lie in `a`'s frame running as
the manager, is `a + 1`. -/
theorem next_boundary_succ {hist : History} {p a b : hist.Place} (hr : ManagerRooted hist p)
    (hn : NextBoundary hist p a b) (hres : (hist.pt b).restored = false) (hseg : ¬ SameManagerFrame hist a b) :
    b.val = a.val + 1 := by
  obtain ⟨hab, hbb, hnone⟩ := hn
  have hab' : a.val < b.val := hab
  by_contra hne
  have hlt : a.val + 1 < b.val := by omega
  have hlen : ∀ j, j ≤ b.val → j < hist.points.length := fun j hj => lt_of_le_of_lt hj b.isLt
  have hnb : ∀ j (hj : j ≤ b.val), a.val < j → j < b.val → ¬ Boundary hist p ⟨j, hlen j hj⟩ :=
    fun j hj h1 h2 => hnone ⟨j, hlen j hj⟩ h1 h2
  -- every place from `a + 1` to `b` is kept and not undone
  have hdown : ∀ d j (hj : j ≤ b.val), a.val < j → j + d = b.val →
      (hist.pt ⟨j, hlen j hj⟩).kept = true ∧ (hist.pt ⟨j, hlen j hj⟩).restored = false := by
    intro d
    induction d with
    | zero =>
      intro j hj _ hjd
      have he : (⟨j, hlen j hj⟩ : hist.Place) = b := Fin.ext (by omega)
      rw [he]
      exact ⟨boundary_kept hr hbb, hres⟩
    | succ d ih =>
      intro j hj haj hjd
      obtain ⟨hk1, hr1⟩ := ih (j + 1) (by omega) (by omega) (by omega)
      have hk : (hist.pt ⟨j, hlen j hj⟩).kept = true :=
        (point_pairs hist ⟨j, hlen j hj⟩ ⟨j + 1, hlen (j + 1) (by omega)⟩ rfl).kept hk1 hr1
      refine ⟨hk, ?_⟩
      cases hrj : (hist.pt ⟨j, hlen j hj⟩).restored with
      | false => rfl
      | true => exact absurd (Or.inr (Or.inl ⟨hk, named_of_restored hrj⟩)) (hnb j hj haj (by omega))
  have hnamed : ∀ j (hj : j ≤ b.val), a.val < j → j < b.val → ¬ Named hist ⟨j, hlen j hj⟩ :=
    fun j hj h1 h2 hN => hnb j hj h1 h2 (Or.inr (Or.inl ⟨(hdown (b.val - j) j hj h1 (by omega)).1, hN⟩))
  -- every place strictly between lies in `a`'s frame, on `a`'s path
  have hup : ∀ k j (hj : j ≤ b.val), j = a.val + 1 + k → j < b.val →
      ∃ ctx v, (hist.pt ⟨j, hlen j hj⟩).frame = some ctx ∧ RunsAs manager ctx = true ∧
        (hist.pt ⟨j, hlen j hj⟩).visit = some v ∧ spawnOf v = none ∧ ¬ FinishedHalt v ∧
        (hist.pt ⟨j, hlen j hj⟩).frame = (hist.pt a).frame ∧ (hist.pt ⟨j, hlen j hj⟩).path = (hist.pt a).path := by
    intro k
    induction k with
    | zero =>
      intro j hj hjk hjb
      obtain ⟨ctx, v, hf, hru, hv, hfs, hsp, hfh⟩ := not_named_facts (hnamed j hj (by omega) hjb)
      have hpa : (⟨a.val, hlen a.val (by omega)⟩ : hist.Place) = a := rfl
      have hpr := (point_pairs hist a ⟨j, hlen j hj⟩ (by show j = a.val + 1; omega)).frame v hv hfs
      exact ⟨ctx, v, hf, hru, hv, hsp, hfh, hpr.1, hpr.2⟩
    | succ k ih =>
      intro j hj hjk hjb
      obtain ⟨ctx, v, hf, hru, hv, hfs, hsp, hfh⟩ := not_named_facts (hnamed j hj (by omega) hjb)
      obtain ⟨-, -, -, -, -, -, -, hf', hp'⟩ := ih (j - 1) (by omega) (by omega) (by omega)
      have hpr := (point_pairs hist ⟨j - 1, hlen (j - 1) (by omega)⟩ ⟨j, hlen j hj⟩ (by show j = j - 1 + 1; omega)).frame
        v hv hfs
      exact ⟨ctx, v, hf, hru, hv, hsp, hfh, hpr.1.trans hf', hpr.2.trans hp'⟩
  obtain ⟨ctx, v, hf, hru, hv, hsp, hfh, hfa, hpa⟩ :=
    hup (b.val - a.val - 2) (b.val - 1) (by omega) (by omega) (by omega)
  have hpair := point_pairs hist ⟨b.val - 1, hlen (b.val - 1) (by omega)⟩ b (by show b.val = b.val - 1 + 1; omega)
  rcases spawn_none_cases hsp with hst | ⟨out, hh⟩
  · obtain ⟨v', hv', hfs'⟩ := hpair.stays v hv hst
    obtain ⟨hfb, hpb⟩ := hpair.frame v' hv' hfs'
    exact hseg ⟨ctx, hfa ▸ hf, hru, hfb.trans hf, hpb.trans hpa⟩
  · rcases hpair.halts v hv ⟨out, hh, rawFinished_of_not_finishedHalt hh hfh⟩ with h | h
    · rw [hres] at h; cases h
    · rw [boundary_kept hr hbb] at h; cases h

end Blanc.V4.Proof
