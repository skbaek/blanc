import Blanc.Chain.ScanFramesFacts

/-!
# The token scan's markers were opened at the current place

Goal `blanc-uniswap-line-v1`, unit hist-d6. Contract-neutral. A **marker** is an open entry of the
token premise's scan whose child finished at entry (`Spawn.atEntry`, a precompile or a code-free
account): it is opened at its site and closed at the very next point. So after the scan arrives at
a place `j`, every marker on its stack was opened at `j` itself, by the visit at `j`
(`scan_markers`). The proof is a fold invariant over the shape scan: every arrival first drops the
markers on top (`dropWhile`), and below the top no entry is a marker (`scan_frames`' second clause),
so the only marker an arrival can leave is the entry it opens.
-/

namespace Blanc.Chain

open Jaune

/-- Below a list whose tail holds no marker, dropping the leading markers leaves none. -/
theorem dropWhile_no_marker : ∀ (L : List Shape), (∀ e ∈ L.tail, e.sp.atEntry = false) →
    ∀ e ∈ L.dropWhile (·.sp.atEntry), e.sp.atEntry = false
  | [], _, e, he => by cases he
  | x :: L, h, e, he => by
    rw [List.dropWhile_cons] at he
    split at he
    · exact h e ((List.dropWhile_suffix _).subset he)
    · rename_i hx
      rcases List.mem_cons.mp he with rfl | he
      · exact Bool.eq_false_iff.mpr hx
      · exact h e he

/-- **One arrival leaves only the marker it opens.** -/
theorem fstep_markers (S : FScan) (pt : Point) (h : ∀ e ∈ S.stack.tail, e.sp.atEntry = false) :
    ∀ e ∈ (fstep S pt).stack, e.sp.atEntry = true → e.site = S.pos := by
  have h3 : ∀ e ∈ (if pt.closes then (S.stack.dropWhile (·.sp.atEntry)).drop 1
      else S.stack.dropWhile (·.sp.atEntry)), e.sp.atEntry = false := by
    intro e he
    split at he
    · exact dropWhile_no_marker _ h e (List.drop_subset _ _ he)
    · exact dropWhile_no_marker _ h e he
  intro e he hm
  unfold fstep at he
  dsimp only at he
  revert he
  rcases hv : pt.visit with _ | v
  · intro he
    rw [h3 e he] at hm
    cases hm
  · dsimp only
    rcases hsp : spawnOf v with _ | sp
    · intro he
      rw [h3 e he] at hm
      cases hm
    · intro he
      rcases List.mem_cons.mp he with rfl | he
      · rfl
      · rw [h3 e he] at hm
        cases hm

/-- **The shape scan's markers were opened at the current place**, along a list it fits. -/
theorem shape_markers (L : List Point) (hfit : FitsAlong FScan.init L) (j : Nat) (hj : j < L.length) :
    ∀ e ∈ ((L.take (j + 1)).foldl fstep FScan.init).stack, e.sp.atEntry = true → e.site = j := by
  have hpos := (prov L j (Nat.le_of_lt hj)).1
  have htail : ∀ e ∈ ((L.take j).foldl fstep FScan.init).stack.tail, e.sp.atEntry = false := by
    rcases j with _ | k
    · intro e he
      simp only [List.take_zero, List.foldl_nil, FScan.init, List.tail_nil] at he
      cases he
    · exact (fitsAlong_get L FScan.init hfit k (Nat.lt_of_succ_lt hj)).2.1
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
    List.foldl_cons, List.foldl_nil]
  intro e he hm
  rw [fstep_markers _ _ htail e he hm, hpos]

/-- **The scan's markers were opened at the current place, by its visit.** After the scan arrives at
a place `j`, every marker on its stack is sited at `j`, and the visit at `j` spawns its child in
the frame of the marker's site context. -/
theorem scan_markers (m tok : Address) (bal : World → Nat) (start : Nat) (hist : History) (j : hist.Place) :
    ∀ e ∈ (scanAt m tok bal start hist.points j.val).stack, e.sp.atEntry = true →
      e.site = j.val ∧ ∃ v, (hist.pt j).visit = some v ∧ spawnOf v = some e.sp ∧
        e.siteCtx = v.node.start.context := by
  intro e he hm
  have hsh := (foldl_shape m tok bal start (hist.points.take (j.val + 1)) {} trivial).1
  have hsite : e.site = j.val := by
    have hmk := shape_markers hist.points (seg_history hist FScan.init rfl).1 j.val j.isLt e.shape
    unfold scanAt at he
    have hF : (hist.points.take (j.val + 1)).foldl fstep FScan.init =
        ((hist.points.take (j.val + 1)).foldl (arrive m tok bal start) {}).shape := hsh.symm
    rw [hF] at hmk
    exact hmk (List.mem_map_of_mem he) hm
  obtain ⟨-, -, hprov, -⟩ := scan_frames m tok bal start hist j
  obtain ⟨-, pt, v, hpt, hv, hsp, hctx⟩ := hprov e (List.mem_append_left _ he)
  have hj : hist.points[j.val]? = some (hist.pt j) := List.getElem?_eq_getElem j.isLt
  rw [hsite, hj, Option.some.injEq] at hpt
  subst hpt
  exact ⟨hsite, v, hv, hsp, hctx⟩

/-- The leading markers of the scan's stack, each opened at the current place by its visit. -/
theorem scan_takeWhile_markers (m tok : Address) (bal : World → Nat) (start : Nat) (hist : History)
    (j : hist.Place) :
    ∀ e ∈ (scanAt m tok bal start hist.points j.val).stack.takeWhile (·.sp.atEntry),
      e.sp.atEntry = true ∧ e.site = j.val ∧ ∃ v, (hist.pt j).visit = some v ∧ spawnOf v = some e.sp ∧
        e.siteCtx = v.node.start.context := by
  intro e he
  have hm : e.sp.atEntry = true := List.mem_takeWhile_imp (p := fun x : Open => x.sp.atEntry) he
  exact ⟨hm, scan_markers m tok bal start hist j e ((List.takeWhile_prefix _).subset he) hm⟩

end Blanc.Chain
