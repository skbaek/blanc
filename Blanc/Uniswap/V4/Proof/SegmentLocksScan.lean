import Blanc.Uniswap.V4.Proof.SegmentLocksEntry

/-! While the active depth stays above an enclosing frame, its incoming call remains in the scan. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain

/-- The scan's non-marker shapes. Allowance changes and restores do not change them. -/
def scanBody (s : Scan) : List Shape := s.shape.stack.dropWhile (·.sp.atEntry)

theorem scanBody_split {s : Scan} {M T : List Open} (hs : s.stack = M ++ T)
    (hM : ∀ e ∈ M, e.sp.atEntry = true) (hT : ∀ e ∈ T, e.sp.atEntry = false) :
    scanBody s = T.map Open.shape := by
  have hsplit := split_while (M.map Open.shape) (T.map Open.shape) (by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact hM x hx) (by
    intro e he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    exact hT x hx)
  unfold scanBody Scan.shape
  dsimp only
  rw [hs, List.map_append]
  exact hsplit.2

private theorem scanBody_from_open {hist : History} {j : hist.Place} {v : Frame.Run.Visit} {sp : Spawn}
    (hv : (hist.pt j).visit = some v) (hsp : spawnOf v = some sp) (m tok : Address)
    (bal : World → Nat) (start : Nat) :
    ∃ e T, (scanAt m tok bal start hist.points j.val).stack = e :: T ∧ e.sp = sp ∧
      (∀ x ∈ T, x.sp.atEntry = false) ∧
      scanBody (scanAt m tok bal start hist.points j.val) = if sp.atEntry then T.map Open.shape
        else (e :: T).map Open.shape := by
  obtain ⟨e, T, hs, _, _, he, hT⟩ := scan_visit_spawn hv hsp m tok bal start
  refine ⟨e, T, hs, he, hT, ?_⟩
  cases ha : sp.atEntry with
  | false =>
    rw [ite_eq_right Bool.false_ne_true]
    apply scanBody_split (M := []) hs (nil_all_open _)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | h
    · rw [he, ha]
    · exact hT x h
  | true =>
    rw [ite_eq_left rfl]
    apply scanBody_split (M := [e]) hs (hT := hT)
    intro x hx
    rw [List.mem_singleton] at hx
    subst x
    rw [he, ha]

/-- A visit that opens a running child adds one non-marker above the enclosing call sites.
Other points have one non-marker per frame enclosing the current one. -/
theorem scanBody_length (hist : History) (j : hist.Place) (m tok : Address) (bal : World → Nat) (start : Nat) :
    (scanBody (scanAt m tok bal start hist.points j.val)).length =
      match (hist.pt j).visit.bind spawnOf with
      | some sp => if sp.atEntry then (hist.pt j).openFrames.tail.length else (hist.pt j).openFrames.length
      | none => (hist.pt j).openFrames.tail.length := by
  let S := scanAt m tok bal start hist.points j.val
  have sites := congrArg List.length (scan_frames m tok bal start hist j).1
  rw [List.length_map] at sites
  unfold Point.openSites at sites
  rcases hspawn : (hist.pt j).visit.bind spawnOf with _ | sp
  · rw [hspawn] at sites
    have hnone (e : Open) (he : e ∈ S.stack) : e.sp.atEntry = false := by
      apply Bool.eq_false_iff.mpr
      intro ha
      obtain ⟨_, v, hv, hsp, _⟩ := scan_markers m tok bal start hist j e he ha
      rw [hv, Option.bind_some, hsp] at hspawn
      cases hspawn
    rw [scanBody_split (M := []) (T := S.stack) rfl (nil_all_open _) hnone, List.length_map]
    exact sites
  · rw [hspawn] at sites
    dsimp only at sites ⊢
    obtain ⟨v, hv, hsp⟩ := Option.bind_eq_some_iff.mp hspawn
    obtain ⟨e, T, hs, he, hT, body⟩ := scanBody_from_open hv hsp m tok bal start
    rw [body]
    cases ha : sp.atEntry
    · rw [ite_eq_right Bool.false_ne_true, List.length_map]
      rw [← hs]
      exact sites
    · simp only [ite_true, List.length_map, List.length_tail]
      rw [hs, List.length_cons] at sites
      rw [← sites, Nat.add_sub_cancel]

private theorem scanBody_adjacent {hist : History} {a b : hist.Place} (hnx : b.val = a.val + 1)
    (m tok : Address) (bal : World → Nat) (start : Nat) :
    let A := scanBody (scanAt m tok bal start hist.points a.val)
    let B := scanBody (scanAt m tok bal start hist.points b.val)
    A <:+ B ∨ B = A.drop 1 := by
  let s := scanBefore m tok bal start hist.points b.val
  let t := scanAt m tok bal start hist.points b.val
  have hs : s = scanAt m tok bal start hist.points a.val := by
    dsimp only [s]
    rw [hnx, scanBefore_succ]
  change scanBody (scanAt m tok bal start hist.points a.val) <:+ scanBody t ∨ _
  rw [← hs]
  obtain ⟨M, T, hstack, hM, hT⟩ := scan_split m tok bal start hist b.val
  change s.stack = M ++ T at hstack
  have hb := (foldl_shape m tok bal start (hist.points.take b.val) {} trivial).2
  have hshape : t.shape = fstep s.shape (hist.pt b) :=
    (congrArg Scan.shape (scanAt_succ _ _ _ _ _ _ _ (getElem?_pt hist b))).trans
      (arrive_shape m tok bal start s (hist.pt b) hb)
  let X := M.map Open.shape
  let Y := T.map Open.shape
  have hX (x : Shape) (hx : x ∈ X) : x.sp.atEntry = true := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hM e he
  have hY (x : Shape) (hx : x ∈ Y) : x.sp.atEntry = false := by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact hT e he
  have hstack' : s.shape.stack = X ++ Y := by
    change s.stack.map Open.shape = _
    rw [hstack, List.map_append]
  have hB := (fstep_split (pt := hist.pt b) hstack' hX hY).1
  unfold scanBody
  rw [hshape, hstack', (split_while X Y hX hY).2]
  have hdrop (Z : List Shape) (hZ : ∀ x ∈ Z, x.sp.atEntry = false) : Z.dropWhile (·.sp.atEntry) = Z :=
    (split_while [] Z (fun _ hx => nomatch hx) hZ).2
  cases hc : (hist.pt b).closes with
  | true =>
    have hv := (exit_point_shape hist b.val (hist.pt b) (getElem?_pt hist b) hc).2
    rw [hc, hv, ite_eq_left rfl] at hB
    rw [hB, hdrop _ (fun x hx => hY x (List.mem_of_mem_drop hx))]
    exact .inr rfl
  | false =>
    rw [hc, ite_eq_right Bool.false_ne_true] at hB
    cases hv : (hist.pt b).visit with
    | none =>
      rw [hv] at hB
      rw [hB, hdrop Y hY]
      exact .inl List.suffix_rfl
    | some v =>
      rw [hv] at hB
      dsimp only at hB
      cases hsp : spawnOf v with
      | none =>
        rw [hsp] at hB
        rw [hB, hdrop Y hY]
        exact .inl List.suffix_rfl
      | some sp =>
        rw [hsp] at hB
        dsimp only at hB
        rw [hB, List.dropWhile_cons]
        change Y <:+ (if sp.atEntry = true then Y.dropWhile (·.sp.atEntry) else _ :: Y) ∨ _
        split
        · rw [hdrop Y hY]
          exact .inl List.suffix_rfl
        · exact .inl (List.suffix_append [_] Y)

private theorem suffix_of_drop_one {T S : List Shape} (h : T <:+ S) (hl : T.length ≤ (S.drop 1).length) :
    T <:+ S.drop 1 := by
  obtain ⟨P, rfl⟩ := h
  cases P with
  | nil =>
    rw [List.nil_append, List.length_drop] at hl
    have hnil := List.length_eq_zero_iff.mp (show T.length = 0 by omega)
    subst T
    exact List.suffix_rfl
  | cons h rest => exact List.suffix_append rest T

/-- A non-marker suffix remains when the enclosing depth never falls below its length. -/
theorem scanBody_interval {hist : History} {a b : hist.Place} {T : List Shape} (hab : a ≤ b)
    (m tok : Address) (bal : World → Nat) (start : Nat)
    (hstart : T <:+ scanBody (scanAt m tok bal start hist.points a.val))
    (hlen : ∀ j : hist.Place, a < j → j ≤ b → T.length ≤ (scanBody (scanAt m tok bal start hist.points j.val)).length) :
    T <:+ scanBody (scanAt m tok bal start hist.points b.val) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact hstart
  let r : hist.Place := ⟨b.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt⟩
  have hnx : b.val = r.val + 1 := by
    have h : a.val < b.val := hlt
    dsimp only [r]
    omega
  have har : a ≤ r := by
    have h : a.val < b.val := hlt
    change a.val ≤ r.val
    omega
  have hrb : r < b := by change r.val < b.val; omega
  have hpre := scanBody_interval har m tok bal start hstart
    (fun j haj hjr => hlen j haj (le_trans hjr (le_of_lt hrb)))
  rcases scanBody_adjacent hnx m tok bal start with hs | hd
  · exact hpre.trans hs
  · have hh := hlen b hlt (le_refl _)
    rw [hd] at hh ⊢
    exact suffix_of_drop_one hpre hh
termination_by b.val

end Blanc.V4.Proof
