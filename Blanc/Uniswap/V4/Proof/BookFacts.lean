import Blanc.Uniswap.V4.Proof.Book
import Blanc.Chain.SpineBridgeFacts

/-!
# H2 and H9: fresh words, and the history invariant at the root

Proofs of `FreshZeroAtStatement`, `FreshZeroDesignStatement` (H2) and of H9 from the owed scan
fact `ScanQuietRootStatement` (`Blanc/Uniswap/V4/Proof/Book.lean`). Goal `blanc-uniswap-line-v1`,
unit hist-b.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

/-! ## `spanPre` is monotone in its end -/

theorem spanPre_mono (m : Address) (hist : History) {p a b : hist.Place} (hab : a ≤ b) :
    ∀ x ∈ spanPre m hist p a, x ∈ spanPre m hist p b := by
  intro x hx
  unfold spanPre at hx ⊢
  obtain ⟨⟨pt, j⟩, hmem, hpt⟩ := List.mem_filterMap.mp hx
  obtain ⟨hz, hc⟩ := List.mem_filter.mp hmem
  refine List.mem_filterMap.mpr ⟨⟨pt, j⟩, List.mem_filter.mpr ⟨hz, ?_⟩, hpt⟩
  simp only [decide_eq_true_eq] at hc ⊢
  exact ⟨hc.1, Nat.le_trans hc.2 hab⟩

/-! ## H2 -/

/-- **H2, fresh words at a place** (`FreshZeroAtStatement`). -/
theorem freshZero_at : FreshZeroAtStatement := by
  intro hist p a b L hr _hpa hab hs hkept x hx hxa hxc j hj
  have hP : ∀ y, y ∈ spanPre manager hist p b ++ L.toList → y ∈ spanPre manager hist p b ++ L.toList ++ constantPres :=
    fun y hy => List.mem_append_left _ hy
  have hlt : hashSlot x j < 2 ^ 256 := Nat.mod_lt _ (by norm_num only)
  have hna : ¬ Attributed (spanPre manager hist p a ++ constantPres) (hashSlot x j) := by
    rintro (h | ⟨y, hy, i, hi, heq⟩)
    · exact hs.2 x (hP x hx) j hj _ h rfl
    · have hy' : y ∈ spanPre manager hist p b ++ L.toList ++ constantPres := by
        rcases List.mem_append.mp hy with hy | hy
        · exact List.mem_append_left _ (List.mem_append_left _ (spanPre_mono manager hist hab y hy))
        · exact List.mem_append_right _ hy
      obtain ⟨rfl, -⟩ := hs.1 x (hP x hx) y hy' j hj i hi heq
      rcases List.mem_append.mp hy with hy | hy
      · exact hxa hy
      · exact hxc hy
  obtain ⟨hsl, htl⟩ := hkept _ hlt hna
  rw [hsl, htl]
  refine ⟨?_, hr.1.2.2 _ hlt⟩
  have hne : hashSlot x j ≠ 0 := hs.2 x (hP x hx) j hj 0 (by unfold plainSlots; norm_num only)
  rcases hr.1.2.1 _ hlt with h | h
  · exact absurd h hne
  · exact h

/-- **H2, the design's form** (`FreshZeroDesignStatement`). -/
theorem freshZero_design : FreshZeroDesignStatement := by
  intro hist p a b L new hr hpa hab hs hkept hnew x hx hxS j hj
  exact freshZero_at hist p a b L hr hpa hab hs hkept x (hnew x hx).1 hxS (hnew x hx).2 j hj

/-! ## H9 -/

/-- At a rooted place the visit's frame does not run as the manager. -/
theorem root_not_manager {hist : History} {p : hist.Place} (hr : ManagerRooted hist p)
    {v : Frame.Run.Visit} (hv : (hist.pt p).visit = some v) :
    RunsAs manager v.node.start.context = false := by
  have ho := visit_point hist p.val (hist.pt p) v (getElem?_pt hist p) hv
  have hne := hr.2.2.1 v.node.start.context (by rw [ho]; exact List.mem_cons_self ..)
  unfold RunsAs
  exact beq_false_of_ne hne

/-- At a rooted place the manager's frames hash nothing (no manager frame is open there). -/
theorem spanPre_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) :
    spanPre manager hist p p = [] := by
  rw [spanPre_range manager hist p p (Nat.le_refl _), Nat.add_sub_cancel_left,
    List.drop_eq_getElem_cons p.isLt, List.take_succ_cons, List.take_zero]
  have hpt : hist.points[p.val] = hist.pt p := by unfold History.pt; rw [List.get_eq_getElem]
  have hvh : visitHash manager (hist.pt p) = none := by
    unfold visitHash
    rcases hv : (hist.pt p).visit with _ | v
    · rfl
    · dsimp only
      rw [root_not_manager hr hv]
      rfl
  rw [hpt]
  simp only [List.filterMap_cons, hvh, List.filterMap_nil]

/-- No allowance is open, and none is in any snapshot. -/
def AllowsNone (s : Scan) : Prop := ∀ e ∈ s.stack, e.allow = none ∧ ∀ x ∈ e.snapshot, x = none

theorem allowsNone_sub {s : Scan} {L : List Open} (h : AllowsNone s) (hL : ∀ e ∈ L, e ∈ s.stack) :
    ∀ e ∈ L, e.allow = none ∧ ∀ x ∈ e.snapshot, x = none := fun e he => h e (hL e he)

/-- Restoring a stack's allowances from an all-none snapshot leaves them none. -/
theorem restoreAllows_none {snap : List (Option Nat)} {st : List Open} (hs : ∀ x ∈ snap, x = none)
    (h : ∀ e ∈ st, e.allow = none ∧ ∀ x ∈ e.snapshot, x = none) :
    ∀ e ∈ restoreAllows snap st, e.allow = none ∧ ∀ x ∈ e.snapshot, x = none := by
  induction st generalizing snap with
  | nil => intro e he; cases he
  | cons a st ih =>
    cases snap with
    | nil => intro e he; cases he
    | cons x snap =>
      intro e he
      unfold restoreAllows at he
      rw [List.zipWith_cons_cons] at he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨hs x (List.mem_cons_self ..), (h a (List.mem_cons_self ..)).2⟩
      · exact ih (fun y hy => hs y (List.mem_cons_of_mem _ hy)) (fun e he => h e (List.mem_cons_of_mem _ he)) e he

/-- The stack an arrival leaves, from the stack after charging, keeps every allowance none. -/
theorem st4_none (m tok : Address) (start pos : Nat) (pt : Point) (st : List Open)
    (h : ∀ e ∈ st, e.allow = none ∧ ∀ x ∈ e.snapshot, x = none) (hpos : pos ≤ start)
    (hgood : pos = start → ∀ v sp, pt.visit = some v → spawnOf v = some sp →
      transferAmount? m tok v.node.start.context sp = none) :
    ∀ e ∈ (match pt.visit with
      | some v =>
        match spawnOf v with
        | some sp =>
          ({ site := pos, siteCtx := v.node.start.context, sp := sp,
              allow := if start ≤ pos then transferAmount? m tok v.node.start.context sp else none,
              snapshot := allows (if pt.closes = true then
                  match st.dropWhile (fun (x : Open) => x.sp.atEntry) with
                  | e :: es => (([e], if pt.restored = true then restoreAllows e.snapshot es else es) :
                      List Open × List Open)
                  | [] => ([], [])
                else ([], st.dropWhile (fun (x : Open) => x.sp.atEntry))).2 } : Open) ::
            (if pt.closes = true then
                match st.dropWhile (fun (x : Open) => x.sp.atEntry) with
                | e :: es => (([e], if pt.restored = true then restoreAllows e.snapshot es else es) :
                    List Open × List Open)
                | [] => ([], [])
              else ([], st.dropWhile (fun (x : Open) => x.sp.atEntry))).2
        | none =>
          (if pt.closes = true then
              match st.dropWhile (fun (x : Open) => x.sp.atEntry) with
              | e :: es => (([e], if pt.restored = true then restoreAllows e.snapshot es else es) :
                  List Open × List Open)
              | [] => ([], [])
            else ([], st.dropWhile (fun (x : Open) => x.sp.atEntry))).2
      | none =>
        (if pt.closes = true then
            match st.dropWhile (fun (x : Open) => x.sp.atEntry) with
            | e :: es => (([e], if pt.restored = true then restoreAllows e.snapshot es else es) :
                List Open × List Open)
            | [] => ([], [])
          else ([], st.dropWhile (fun (x : Open) => x.sp.atEntry))).2),
      e.allow = none ∧ ∀ x ∈ e.snapshot, x = none := by
  have h2 : ∀ e ∈ st.dropWhile (·.sp.atEntry), e.allow = none ∧ ∀ x ∈ e.snapshot, x = none :=
    fun e he => h e ((List.dropWhile_sublist _).subset he)
  generalize hst3 : (if pt.closes = true then
        match st.dropWhile (fun (x : Open) => x.sp.atEntry) with
        | e :: es => (([e], if pt.restored = true then restoreAllows e.snapshot es else es) : List Open × List Open)
        | [] => ([], [])
      else ([], st.dropWhile (fun (x : Open) => x.sp.atEntry))).2 = st3
  have h3 : ∀ e ∈ st3, e.allow = none ∧ ∀ x ∈ e.snapshot, x = none := by
    rw [← hst3]
    split
    · split
      · rename_i e es hes
        rw [hes] at h2
        have hes' : ∀ x ∈ es, x.allow = none ∧ ∀ y ∈ x.snapshot, y = none :=
          fun x hx => h2 x (List.mem_cons_of_mem _ hx)
        dsimp only
        split
        · exact restoreAllows_none (h2 e (List.mem_cons_self ..)).2 hes'
        · exact hes'
      · intro x hx; cases hx
    · exact h2
  rcases hv : pt.visit with _ | v
  · exact h3
  · dsimp only
    rcases hsp : spawnOf v with _ | sp
    · exact h3
    · dsimp only
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨?_, ?_⟩
        · dsimp only
          by_cases hle : start ≤ pos
          · rw [ite_eq_left hle]
            exact hgood (by omega) v sp hv hsp
          · rw [ite_eq_right hle]
        · intro x hx
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
          exact (h3 e' he').1
      · exact h3 e he

theorem arrive_allowsNone (m tok : Address) (bal : World → Nat) (start : Nat) {s : Scan} {pt : Point}
    (h : AllowsNone s) (hpos : s.pos ≤ start)
    (hgood : s.pos = start → ∀ v sp, pt.visit = some v → spawnOf v = some sp →
      transferAmount? m tok v.node.start.context sp = none) :
    AllowsNone (arrive m tok bal start s pt) ∧ (arrive m tok bal start s pt).pos = s.pos + 1 := by
  refine ⟨?_, rfl⟩
  obtain ⟨pos, prev, stack, closed⟩ := s
  unfold AllowsNone arrive
  dsimp only at hpos hgood h ⊢
  cases prev with
  | none => exact st4_none m tok start pos pt stack h hpos hgood
  | some w =>
    dsimp only
    have hn : ¬ (pt.restored = false ∧ start < pos ∧ bal pt.world < bal w) := fun hc => absurd hc.2.1 (by omega)
    rw [ite_eq_right hn]
    exact st4_none m tok start pos pt stack h hpos hgood

theorem foldl_allowsNone (m tok : Address) (bal : World → Nat) (start : Nat) :
    ∀ (L : List Point) (s : Scan), AllowsNone s → s.pos + L.length ≤ start + 1 →
      (∀ k pt, L[k]? = some pt → s.pos + k = start → ∀ v sp, pt.visit = some v → spawnOf v = some sp →
        transferAmount? m tok v.node.start.context sp = none) →
      AllowsNone (L.foldl (arrive m tok bal start) s)
  | [], s, h, _, _ => h
  | pt :: L, s, h, hl, hg => by
    rw [List.foldl_cons]
    rw [List.length_cons] at hl
    obtain ⟨h', hp'⟩ := arrive_allowsNone m tok bal start (pt := pt) h (by omega)
      (fun he => hg 0 pt rfl (by omega))
    refine foldl_allowsNone m tok bal start L _ h' (by rw [hp']; omega) fun k pt' hk hks => ?_
    exact hg (k + 1) pt' (by rw [List.getElem?_cons_succ]; exact hk) (by rw [hp'] at hks; omega)

theorem transferAmount_none {m tok : Address} {ctx : CallContext} (sp : Spawn) (h : RunsAs m ctx = false) :
    transferAmount? m tok ctx sp = none := by
  unfold transferAmount?
  dsimp only
  split
  · rfl
  · rw [ite_eq_right (fun hc => by rw [h] at hc; exact Bool.false_ne_true hc.1)]

/-- Nothing is in progress at a rooted place. -/
theorem inProgress_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) (tok : Address)
    (bal : World → Nat) : inProgress hist tok bal p p = 0 := by
  have hA : AllowsNone (scan hist tok bal p p) := by
    unfold scan scanAt
    refine foldl_allowsNone manager tok bal p.val _ {} (fun e he => by cases he)
      (by rw [List.length_take]; show 0 + _ ≤ _; omega) fun k pt hk hks v sp hv hsp => ?_
    rw [Nat.zero_add] at hks
    subst hks
    rw [List.getElem?_take, ite_eq_left (by omega), getElem?_pt hist p, Option.some.injEq] at hk
    subst hk
    exact transferAmount_none sp (root_not_manager hr hv)
  unfold inProgress
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  rw [(hA e he).1]
  rfl

/-- Nothing is unposted at a rooted place, given the scan fact. -/
theorem unposted_root (hq : ScanQuietRootStatement) {hist : History} {p : hist.Place}
    (hr : ManagerRooted hist p) (tok : Address) (bal : World → Nat) (c : Address) :
    unposted hist tok bal p p c = 0 := by
  unfold unposted
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  unfold pendingAmount
  dsimp only
  rw [ite_eq_left (hq hist tok bal p hr e he)]

theorem book_nil (w : World) (G : Ghost) (c : Address) : book [] w G c = 0 := by
  unfold book claimHoldersOf poolKeysOf deltaAccountsOf
  simp only [List.filterMap_nil, List.dedup_nil, List.map_nil, List.sum_nil, List.not_mem_nil,
    ite_false, add_zero]

theorem relOn_nil (w : World) (G : Ghost) : RelOn [] w G := by
  intro key hk
  unfold poolKeysOf at hk
  simp only [List.filterMap_nil, List.dedup_nil, List.not_mem_nil] at hk

/-- The empty ghost. -/
def emptyGhost : Ghost := fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, fun _ => default, ∅, fun _ => default⟩

/-- At a rooted place no token is synced (transient storage is empty, so the synced word reads
the zero address). -/
theorem synced_root {hist : History} {p : hist.Place} (hr : ManagerRooted hist p) :
    syncedCurrency (hist.world p) = 0 := by
  unfold syncedCurrency
  rw [hr.1.2.2 syncedCurrencySlot (Nat.mod_lt _ (by norm_num only))]
  rfl

/-- **H9 for a token**, from the owed scan fact. -/
theorem histInv_root_token (hq : ScanQuietRootStatement) : HistInvRootTokenStatement := by
  intro hist c p hr
  refine ⟨emptyGhost, ?_, ?_, ?_⟩
  · rw [spanPre_root hr]; exact relOn_nil _ _
  · dsimp only
    rw [spanPre_root hr, book_nil, unposted_root hq hr, inProgress_root hr]
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    exact Nat.cast_nonneg _
  · intro hs
    rw [synced_root hr] at hs
    exact absurd hs.symm c.addr_ne_zero

/-- **H9 for ether**, from the owed scan fact. -/
theorem histInv_root_ether (hq : ScanQuietRootStatement) : HistInvRootEtherStatement := by
  intro hist p hr
  have hfl : etherInFlight hist p = 0 := by
    unfold etherInFlight
    rcases hv : (hist.pt p).visit with _ | v
    · rfl
    · dsimp only
      rw [root_not_manager hr hv]
      rfl
  refine ⟨emptyGhost, ?_, ?_⟩
  · rw [spanPre_root hr]; exact relOn_nil _ _
  · rw [spanPre_root hr, book_nil, unposted_root hq hr, hfl]
    simp only [Int.cast_zero, Nat.cast_zero, add_zero]
    exact Nat.cast_nonneg _

end Blanc.V4.Proof
