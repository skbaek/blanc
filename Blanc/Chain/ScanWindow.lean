import Blanc.Chain.ScanStatic
import Blanc.Chain.ScanUndoPlaces
import Blanc.Chain.StaticSubtree
import Blanc.Chain.PointPairs

/-!
# The step of a history while a scan entry is open

Goal `blanc-uniswap-line-v1`, unit F6. Contract-neutral: any holder `m`, token address, balance
reader and start.

An open entry of the token premise's scan (`Open`) records the spawn of its call site. A point is in
the entry's **window** (`InWindow`) when it holds the world of a visit spawning the entry's child
(the call site), the world its caller resumes on after the child's result (`afterWorld`), or it is a
point of the child's own events (when the child ran code). The **transition lemma** (`scan_window`):
whenever an entry is open on the scan's stack at a place `j`, the point at `j` is in its window, and
so is the point at `j + 1` unless it is an undoing. Every kind of step is covered: a step inside the
child's subtree (both points are points of the child's events), the call site's entry into the child
(the site, then the child's first visit), the child's return (its last point, then the resumed
world, or on a failed resumption the site's world), and a call that finished at entry (the site,
then the resumed world; at a root's end the root's outcome, which is never a fault in a history,
`kept_fault_free`).

It is proved once over the structure of a history's points (`ev_window` over a frame's events,
lifted through roots, transactions and blocks), from the scan's core bookkeeping (`coreKeep`,
`arrive_visit_core`, `exit_after_child`).

The first consumer is `ScanStaticKeepsStatement` (`scan_static_keeps`): every point of a static
child's window keeps the storage of the child's checkpoint (`static_points_storage`, from J2's strong
form, `Blanc/Chain/StaticSubtree.lean`).
-/

namespace Blanc.Chain

open Jaune

/-! ## Consecutive points along a fold -/

/-- Every two consecutive points of a list satisfy `Q`, read at the state after arriving at the
first. -/
def Along {σ : Type} (F : σ → Point → σ) (Q : σ → Point → Point → Prop) : σ → List Point → Prop
  | s, pt :: pt' :: L => Q (F s pt) pt pt' ∧ Along F Q (F s pt) (pt' :: L)
  | _, _ => True

theorem along_cons {σ : Type} {F : σ → Point → σ} {Q : σ → Point → Point → Prop} {s : σ} {pt : Point}
    {L : List Point} (h1 : ∀ y, L.head? = some y → Q (F s pt) pt y) (h2 : Along F Q (F s pt) L) :
    Along F Q s (pt :: L) := by
  cases L with
  | nil => trivial
  | cons y L => exact ⟨h1 y rfl, h2⟩

theorem along_append {σ : Type} {F : σ → Point → σ} {Q : σ → Point → Point → Prop} :
    ∀ (A B : List Point) (s : σ), Along F Q s A → Along F Q (A.foldl F s) B →
      (∀ x y, A.getLast? = some x → B.head? = some y → Q (A.foldl F s) x y) → Along F Q s (A ++ B)
  | [], _, _, _, hB, _ => hB
  | [a], _, _, _, hB, hj => along_cons (fun y hy => hj a y rfl hy) hB
  | a :: a' :: A, B, s, hA, hB, hj => ⟨hA.1, along_append (a' :: A) B (F s a) hA.2 hB
      (fun x y hx hy => hj x y (by rw [List.getLast?_cons_cons]; exact hx) hy)⟩

theorem along_get {σ : Type} {F : σ → Point → σ} {Q : σ → Point → Point → Prop} :
    ∀ (L : List Point) (s : σ), Along F Q s L → ∀ (j : Nat) (pt pt' : Point), L[j]? = some pt →
      L[j + 1]? = some pt' → Q ((L.take (j + 1)).foldl F s) pt pt'
  | [], _, _, _, _, _, h, _ => by cases h
  | [_], _, _, _, _, _, _, h' => by rw [List.getElem?_cons_succ, List.getElem?_nil] at h'; cases h'
  | a :: a' :: L, s, h, 0, pt, pt', h1, h2 => by
    rw [List.getElem?_cons_zero, Option.some.injEq] at h1
    rw [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
    subst h1; subst h2
    exact h.1
  | a :: a' :: L, s, h, j + 1, pt, pt', h1, h2 => by
    rw [List.getElem?_cons_succ] at h1 h2
    exact along_get (a' :: L) (F s a) h.2 j pt pt' h1 h2

theorem along_mono {σ : Type} {F : σ → Point → σ} {Q₁ Q₂ : σ → Point → Point → Prop} :
    ∀ (L : List Point) (s : σ), (∀ S pt pt', pt ∈ L → pt' ∈ L → Q₁ S pt pt' → Q₂ S pt pt') →
      Along F Q₁ s L → Along F Q₂ s L
  | [], _, _, _ => trivial
  | [_], _, _, _ => trivial
  | a :: a' :: L, s, hq, h => ⟨hq _ a a' List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) h.1,
      along_mono (a' :: L) (F s a)
        (fun S pt pt' h1 h2 => hq S pt pt' (List.mem_cons_of_mem _ h1) (List.mem_cons_of_mem _ h2)) h.2⟩

/-! ## Windows -/

/-- A point is in the **window** of a spawn: it holds the world of a visit spawning the spawn's
child (the call site), or the world the caller resumes on after the child's result, or it is a
point of the child's own events. -/
def InWindow (sp : Spawn) (pt : Point) : Prop :=
  (∃ v, spawnOf v = some sp ∧ pt.world = v.node.start.state.world) ∨
  (∃ res, sp.result = .ok res ∧ pt.world = afterWorld sp.child.checkpoint res) ∨
  ∃ (cr : Frame.Running) (raw : Except Fault Frame.Exit) (t : Frame.Run cr (.exit raw)) (b : Nat)
    (c : Bool) (o : List (List Address)) (path : List Nat) (kept : Bool) (enc : List CallContext)
    (counter : Nat),
    enter sp.child = .run cr ∧ pt ∈ eventPoints b c o (Frame.Run.eventsFrom t path kept true enc counter)

/-- After arriving at `pt`, every open entry whose core is not one of `T`'s has `pt` in its window,
and `pt'` too unless `pt'` is an undoing. -/
def WinQ (T : List Open) (S : Scan) (pt pt' : Point) : Prop :=
  ∀ e ∈ S.stack, e.core ∈ T.map Open.core ∨ (InWindow e.sp pt ∧ (pt'.restored = false → InWindow e.sp pt'))

theorem winQ_congr {T T' : List Open} (h : T.map Open.core = T'.map Open.core) {S : Scan} {pt pt' : Point}
    (hq : WinQ T S pt pt') : WinQ T' S pt pt' := by
  intro e he
  rw [← h]
  exact hq e he

/-- What the stack after a frame's last point holds of a marker: the last point is in its window,
the frame does not finish, and a frame outcome with a world holds the world resumed on after the
marker's child. -/
def LastWin (out : Except Fault Frame.Exit) (S : Scan) (lp : Point) : Prop :=
  ∀ x ∈ S.stack, x.sp.atEntry = true → InWindow x.sp lp ∧ Frame.rawFinished out = false ∧
    ∀ ex, out = .ok ex → ∃ res, x.sp.result = .ok res ∧ ex.state.world = afterWorld x.sp.child.checkpoint res

/-- What the scan does across a frame's events. -/
def EvWin {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) : Prop :=
  ∀ (m tok : Address) (bal : World → Nat) (start b : Nat) (c : Bool) (path : List Nat) (kept fs : Bool)
    (enc : List CallContext) (counter : Nat) (o : List (List Address)) (s : Scan) (M T : List Open),
    s.stack = M ++ T → (∀ e ∈ M, e.sp.atEntry = true) → (∀ e ∈ T, e.sp.atEntry = false) →
    Along (arrive m tok bal start) (WinQ T) s (eventPoints b c o (Frame.Run.eventsFrom t path kept fs enc counter)) ∧
    ∀ lp, (eventPoints b c o (Frame.Run.eventsFrom t path kept fs enc counter)).getLast? = some lp →
      LastWin out ((eventPoints b c o (Frame.Run.eventsFrom t path kept fs enc counter)).foldl
        (arrive m tok bal start) s) lp

theorem mem_of_head_append {A B : List Point} {y : Point} (hA : A ≠ []) (h : (A ++ B).head? = some y) :
    y ∈ A := by
  cases A with
  | nil => exact absurd rfl hA
  | cons a A =>
    rw [List.cons_append, List.head?_cons, Option.some.injEq] at h
    subst h
    exact List.mem_cons_self

theorem getLast?_of_append {A B : List Point} {x : Point} (hB : B ≠ []) (h : (A ++ B).getLast? = some x) :
    B.getLast? = some x := by
  rw [List.getLast?_append] at h
  cases hb : B.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp hb) hB
  | some y => rw [hb, Option.some_or] at h; rw [h]

theorem eventPoints_ne_nil {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (b : Nat) (c : Bool) (o : List (List Address)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (counter : Nat) : eventPoints b c o (Frame.Run.eventsFrom t path kept fs enc counter) ≠ [] := by
  obtain ⟨E, hE⟩ := eventsFrom_head t path kept fs enc counter
  rw [hE, eventPoints]
  exact List.cons_ne_nil _ _

theorem exitWorld?_ok (ex : Frame.Exit) : exitWorld? (.ok ex) = some ex.state.world := by
  rcases ex with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ <;> rfl

/-- The window of a child that ran code, from the caller's side: a point of the child's events is in
it, and so, unless it is an undoing, is the return boundary. -/
theorem child_window {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit}
    (he : enter f = .run cr) (child : Frame.Run cr (.exit raw)) (b : Nat) (c : Bool) (o : List (List Address))
    (path : List Nat) (kept : Bool) (enc : List CallContext) {pt : Point}
    (hpt : pt ∈ eventPoints b c o (Frame.Run.eventsFrom child path kept true enc 0)) (committed : Bool) :
    InWindow ⟨f, raw >>= settle f, false, committed⟩ pt :=
  .inr (.inr ⟨cr, raw, child, b, c, o, path, kept, enc, 0, he, hpt⟩)

/-! ## Across a frame's events -/

theorem ev_window : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
    (he : e = .exit out), EvWin (he ▸ t) := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | @halt r0 o0 hs =>
    intro out he
    cases he
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom, eventPoints, eventPoints]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .halt hs⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1) hs0 hM hT rfl rfl
    refine ⟨trivial, fun lp _ x hx hat => ?_⟩
    rw [List.foldl_cons, List.foldl_nil, hst] at hx
    rw [hT1a x hx] at hat
    cases hat
  | @next r0 pc0 st0 e0 hs rest ih =>
    intro out he
    cases he
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom, eventPoints]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .next hs rest⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1) hs0 hM hT rfl rfl
    obtain ⟨h1, h2⟩ := ih out rfl m tok bal start b c path kept false enc counter _ _ [] T1
      (by rw [hst]; rfl) (nil_all_open _) hT1a
    refine ⟨along_cons (fun y _ x hx => .inl ?_)
      (along_mono _ _ (fun _ _ _ _ _ hq => winQ_congr hT1 hq) h1), fun lp hlp => ?_⟩
    · rw [hst] at hx
      rw [← hT1]
      exact List.mem_map_of_mem hx
    · rw [List.foldl_cons]
      exact h2 lp (getLast?_of_append (A := [_]) (eventPoints_ne_nil rest _ _ _ _ _ _ _ _) hlp)
  | @callDone r0 ch0 pd0 pc0 res0 st0 e0 hs he' hr rest ih =>
    intro out he
    cases he
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom, eventPoints]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .callDone hs he' hr rest⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1)
      hs0 hM hT rfl rfl
    obtain ⟨h1, h2⟩ := ih out rfl m tok bal start b c path kept false enc (counter + 1) _ _ [_] T1
      (by rw [hst]; rfl) (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; rfl) hT1a
    obtain ⟨R, hR⟩ := eventsFrom_head rest path kept false enc (counter + 1)
    obtain ⟨res, hres, hw⟩ := resumeCaller_ok_world hr
    refine ⟨along_cons (fun y hy x hx => ?_)
      (along_mono _ _ (fun _ _ _ _ _ hq => winQ_congr hT1 hq) h1), fun lp hlp => ?_⟩
    · rw [hst] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · refine .inr ⟨.inl ⟨_, rfl, rfl⟩, fun _ => .inr (.inl ⟨res, hres, ?_⟩)⟩
        rw [hR, eventPoints_head?, Option.some.injEq] at hy
        subst hy
        exact hw
      · rw [← hT1]
        exact .inl (List.mem_map_of_mem hx)
    · rw [List.foldl_cons]
      exact h2 lp (getLast?_of_append (A := [_]) (eventPoints_ne_nil rest _ _ _ _ _ _ _ _) hlp)
  | @callRan r0 f pend pc cr raw st e0 hs he' child hr rest ihc ihr =>
    intro out heq
    cases heq
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .callRan hs he' child hr rest⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1)
      hs0 hM hT rfl rfl
    rw [eventPoints, eventPoints_append, eventPoints]
    set V : Frame.Run.Visit := ⟨⟨_, _, .callRan hs he' child hr rest⟩, path, kept, fs, enc⟩ with hV
    set S1 := arrive m tok bal start s (eventPoint b c o (.visit V)).1 with hS1
    set sp : Spawn := ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩ with hsp
    set e := openedAt m tok start s.pos V sp T1
    set o1 := (eventPoint b c o (.visit V)).2
    set Lc := eventPoints b c o1 (Frame.Run.eventsFrom child (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0) with hLc
    set pte := (eventPoint b c (outerAfter b c o1 (Frame.Run.eventsFrom child (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0)) (.exit V)).1 with hpte
    have hall : ∀ x ∈ e :: T1, x.sp.atEntry = false := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hT1a x hx
    have hS1st : S1.stack = [] ++ e :: T1 := by rw [hS1, hst]; rfl
    obtain ⟨c1, c2⟩ := ihc raw rfl m tok bal start b c (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0 o1 S1 [] (e :: T1) hS1st
      (nil_all_open _) hall
    obtain ⟨Mc, Tc, hcs, hMc, hTc, hTce⟩ := coreKeep child raw rfl m tok bal start b c (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0 o1 S1 [] (e :: T1) hS1st
      (nil_all_open _) hall
    obtain ⟨-, -, -, -, -, hx3, hx4, -⟩ := exit_after_child m tok bal start (pt := pte) hcs hMc hTc hTce rfl rfl rfl
    obtain ⟨r1, r2⟩ := ihr out rfl m tok bal start b c path kept false enc (counter + 1) _ _ [] _ rfl
      (nil_all_open _) hx3
    obtain ⟨hxw, -, -, hxr, -⟩ := eventPoint_exit_ran b c (outerAfter b c o1 (Frame.Run.eventsFrom child
      (path ++ [counter]) (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0)) V
      (f := f) (cr := cr) (raw := raw) (pc := pc) (s := st) rfl
    obtain ⟨res, hres, hw⟩ := resumeCaller_ok_world hr
    have hne := eventPoints_ne_nil child b c o1 (path ++ [counter]) (kept && Frame.settlementCommits f raw) true
      (r0.context :: enc) 0
    -- the child's entry
    have hcore : ∀ x : Open, x.core ∈ (e :: T1).map Open.core → x.core ∈ T.map Open.core ∨ x.sp = sp := by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact .inr (by rw [← Open.core_sp x, h]; rfl)
      · rw [hT1] at h
        exact .inl h
    refine ⟨along_cons (fun y hy x hx => ?_) (along_append _ _ _ (along_mono _ _
      (fun S pt pt' hpt hpt' hq x hx => ?_) c1) (along_cons (fun y _ x hx => .inl ?_) ?_)
      (fun x y hx hy z hz => ?_)), fun lp hlp => ?_⟩
    · rw [hst] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr ⟨.inl ⟨V, rfl, rfl⟩, fun _ => child_window he' child b c o1 (path ++ [counter])
          (kept && Frame.settlementCommits f raw) (r0.context :: enc) (mem_of_head_append hne hy) _⟩
      · rw [← hT1]
        exact .inl (List.mem_map_of_mem hx)
    · rcases hq x hx with h | h
      · rcases hcore x h with h | h
        · exact .inl h
        · rw [h]
          exact .inr ⟨child_window he' child b c o1 _ _ _ hpt _, fun _ => child_window he' child b c o1 _ _ _ hpt' _⟩
      · exact .inr h
    · rw [← hT1, ← hx4]
      exact List.mem_map_of_mem hx
    · exact along_mono _ _ (fun _ _ _ _ _ hq => winQ_congr (hx4.trans hT1) hq) r1
    · rw [List.head?_cons, Option.some.injEq] at hy
      subst hy
      have hxm := List.mem_of_getLast? hx
      cases hat : z.sp.atEntry
      · have hzT : z ∈ Tc := by
          rw [hcs] at hz
          rcases List.mem_append.mp hz with h | h
          · rw [hMc z h] at hat; cases hat
          · exact h
        rcases hcore z (hTce ▸ List.mem_map_of_mem hzT) with h | h
        · exact .inl h
        · rw [h]
          exact .inr ⟨child_window he' child b c o1 _ _ _ hxm _, fun _ => .inr (.inl ⟨res, hres, by rw [hxw]; exact hw⟩)⟩
      · obtain ⟨hwin, hfin, -⟩ := c2 x hx z hz hat
        refine .inr ⟨hwin, fun hrs => ?_⟩
        rw [hxr] at hrs
        have hcm : Frame.settlementCommits f raw = true := by
          cases hcm : Frame.settlementCommits f raw
          · rw [hcm] at hrs; cases hrs
          · rfl
        rw [Frame.raw_commits_of_settlementCommits hcm] at hfin
        cases hfin
    · rw [List.foldl_cons, List.foldl_append, List.foldl_cons]
      have hl : (eventPoints b c (eventPoint b c (outerAfter b c o1 (Frame.Run.eventsFrom child (path ++ [counter])
          (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0)) (.exit V)).2
          (Frame.Run.eventsFrom rest path kept false enc (counter + 1))).getLast? = some lp := by
        refine getLast?_of_append (A := Lc ++ [pte]) (eventPoints_ne_nil rest _ _ _ _ _ _ _ _) ?_
        rw [List.append_assoc, List.singleton_append]
        exact getLast?_of_append (A := [_]) (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)) hlp
      exact r2 lp hl
  | @callDoneEnd r0 ch0 pd0 pc0 res0 o0 hs he' hr =>
    intro out heq
    cases heq
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom, eventPoints, eventPoints]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .callDoneEnd hs he' hr⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1)
      hs0 hM hT rfl rfl
    refine ⟨trivial, fun lp hlp x hx hat => ?_⟩
    rw [List.getLast?_singleton, Option.some.injEq] at hlp
    subst hlp
    rw [List.foldl_cons, List.foldl_nil, hst] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨.inl ⟨_, rfl, rfl⟩, resumeCaller_error_raw hr, fun ex hex => ?_⟩
      subst hex
      exact resumeCaller_error_world hr
    · rw [hT1a x hx] at hat
      cases hat
  | @callRanEnd r0 f pend pc cr raw out0 hs he' child hr ihc =>
    intro out heq
    cases heq
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .callRanEnd hs he' child hr⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1)
      hs0 hM hT rfl rfl
    rw [eventPoints, eventPoints_append, eventPoints, eventPoints]
    set V : Frame.Run.Visit := ⟨⟨_, _, .callRanEnd hs he' child hr⟩, path, kept, fs, enc⟩ with hV
    set S1 := arrive m tok bal start s (eventPoint b c o (.visit V)).1 with hS1
    set sp : Spawn := ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩ with hsp
    set e := openedAt m tok start s.pos V sp T1
    set o1 := (eventPoint b c o (.visit V)).2
    set Lc := eventPoints b c o1 (Frame.Run.eventsFrom child (path ++ [counter]) false true (r0.context :: enc) 0)
      with hLc
    set pte := (eventPoint b c (outerAfter b c o1 (Frame.Run.eventsFrom child (path ++ [counter])
      false true (r0.context :: enc) 0)) (.exit V)).1 with hpte
    have hall : ∀ x ∈ e :: T1, x.sp.atEntry = false := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hT1a x hx
    have hS1st : S1.stack = [] ++ e :: T1 := by rw [hS1, hst]; rfl
    obtain ⟨c1, c2⟩ := ihc raw rfl m tok bal start b c (path ++ [counter]) false true (r0.context :: enc) 0 o1
      S1 [] (e :: T1) hS1st (nil_all_open _) hall
    obtain ⟨Mc, Tc, hcs, hMc, hTc, hTce⟩ := coreKeep child raw rfl m tok bal start b c (path ++ [counter])
      false true (r0.context :: enc) 0 o1 S1 [] (e :: T1) hS1st (nil_all_open _) hall
    obtain ⟨-, -, -, -, -, hx3, -, -⟩ := exit_after_child m tok bal start (pt := pte) hcs hMc hTc hTce rfl rfl rfl
    obtain ⟨-, hxr, -⟩ := eventPoint_exit_ranEnd b c (outerAfter b c o1 (Frame.Run.eventsFrom child
      (path ++ [counter]) false true (r0.context :: enc) 0)) V (f := f) (cr := cr) (raw := raw) (o' := out0) rfl
    have hxw : pte.world = (exitWorld? out0).getD r0.state.world := rfl
    have hne := eventPoints_ne_nil child b c o1 (path ++ [counter]) false true (r0.context :: enc) 0
    have hcore : ∀ x : Open, x.core ∈ (e :: T1).map Open.core → x.core ∈ T.map Open.core ∨ x.sp = sp := by
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · exact .inr (by rw [← Open.core_sp x, h]; rfl)
      · rw [hT1] at h
        exact .inl h
    refine ⟨along_cons (fun y hy x hx => ?_) (along_append _ _ _ (along_mono _ _
      (fun S pt pt' hpt hpt' hq x hx => ?_) c1) trivial (fun x y hx hy z hz => ?_)), fun lp hlp z hz hat => ?_⟩
    · rw [hst] at hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact .inr ⟨.inl ⟨V, rfl, rfl⟩, fun _ => child_window he' child b c o1 (path ++ [counter])
          false (r0.context :: enc) (mem_of_head_append hne hy) _⟩
      · rw [← hT1]
        exact .inl (List.mem_map_of_mem hx)
    · rcases hq x hx with h | h
      · rcases hcore x h with h | h
        · exact .inl h
        · rw [h]
          exact .inr ⟨child_window he' child b c o1 _ _ _ hpt _, fun _ => child_window he' child b c o1 _ _ _ hpt' _⟩
      · exact .inr h
    · rw [List.head?_cons, Option.some.injEq] at hy
      subst hy
      have hxm := List.mem_of_getLast? hx
      cases hat : z.sp.atEntry
      · have hzT : z ∈ Tc := by
          rw [hcs] at hz
          rcases List.mem_append.mp hz with h | h
          · rw [hMc z h] at hat; cases hat
          · exact h
        rcases hcore z (hTce ▸ List.mem_map_of_mem hzT) with h | h
        · exact .inl h
        · rw [h]
          refine .inr ⟨child_window he' child b c o1 _ _ _ hxm _, fun _ => ?_⟩
          unfold InWindow
          rw [hxw]
          rcases out0 with fault | ex
          · exact .inl ⟨V, rfl, rfl⟩
          · rw [exitWorld?_ok, Option.getD_some]
            exact .inr (.inl (resumeCaller_error_world hr))
      · obtain ⟨hwin, hfin, -⟩ := c2 x hx z hz hat
        refine .inr ⟨hwin, fun hrs => ?_⟩
        rw [hxr] at hrs
        have hcm : Frame.settlementCommits f raw = true := by
          cases hcm : Frame.settlementCommits f raw
          · rw [hcm] at hrs; cases hrs
          · rfl
        rw [Frame.raw_commits_of_settlementCommits hcm] at hfin
        cases hfin
    · rw [List.foldl_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at hz
      rw [hx3 z hz] at hat
      cases hat

/-! ## Through a history's points -/

/-- An arrival outside every frame from a stack of markers drops them. -/
theorem arrive_drop_markers (m tok : Address) (bal : World → Nat) (start : Nat) {s : Scan} {pt : Point}
    (hM : ∀ e ∈ s.stack, e.sp.atEntry = true) (hv : pt.visit = none) (hc : pt.closes = false) :
    (arrive m tok bal start s pt).stack = [] := by
  have hM1 := atEntry_of_core (chargedStack_core bal start s pt) true hM
  obtain ⟨-, hd⟩ := split_while_open (chargedStack bal start s pt) [] hM1 (nil_all_open _)
  rw [List.append_nil] at hd
  rw [arrive_eq]
  unfold arriveFrom
  simp only [hd, hc, hv, Bool.false_eq_true, ite_false]

/-- A list of points the shape scan crosses from an empty stack to an empty stack is crossed so by
the scan. -/
theorem seg_scan {L : List Point} (h : Seg L) (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan)
    (hs : s.stack = []) : (L.foldl (arrive m tok bal start) s).stack = [] := by
  obtain ⟨h1, -⟩ := foldl_shape m tok bal start L s (by rw [hs]; trivial)
  have h2 := (h s.shape (by unfold Scan.shape; rw [hs]; rfl)).2
  rw [← h1] at h2
  have h3 : (L.foldl (arrive m tok bal start) s).stack.map Open.shape = [] := h2
  exact List.map_eq_nil_iff.mp h3

/-- From an empty stack, the windows hold along a list of points, and the shape scan crosses it to
an empty stack. -/
def WinSeg (m tok : Address) (bal : World → Nat) (start : Nat) (L : List Point) : Prop :=
  Seg L ∧ ∀ s : Scan, s.stack = [] → Along (arrive m tok bal start) (WinQ []) s L

section Lift

variable (m tok : Address) (bal : World → Nat) (start : Nat)

theorem winSeg_nil : WinSeg m tok bal start [] := ⟨seg_nil, fun _ _ => trivial⟩

theorem winSeg_append {A B : List Point} (hA : WinSeg m tok bal start A) (hB : WinSeg m tok bal start B) :
    WinSeg m tok bal start (A ++ B) :=
  ⟨seg_append hA.1 hB.1, fun s hs => along_append A B s (hA.2 s hs) (hB.2 _ (seg_scan hA.1 m tok bal start s hs))
    (fun _ _ _ _ e he => by rw [seg_scan hA.1 m tok bal start s hs] at he; cases he)⟩

theorem winSeg_neutral {pt : Point} (h : Neutral pt) : WinSeg m tok bal start [pt] :=
  ⟨seg_neutral h, fun _ _ => trivial⟩

theorem winSeg_neutrals : ∀ L : List Point, (∀ pt ∈ L, Neutral pt) → WinSeg m tok bal start L
  | [], _ => winSeg_nil m tok bal start
  | pt :: L, h => winSeg_append m tok bal start (A := [pt]) (winSeg_neutral m tok bal start (h pt List.mem_cons_self))
      (winSeg_neutrals L fun q hq => h q (List.mem_cons_of_mem _ hq))

theorem winSeg_root (b : Nat) (root : TopLevel.Execution) (hout : ∃ x, root.outcome = .ok x) :
    WinSeg m tok bal start (rootPoints b root) := by
  refine ⟨seg_root b root, fun s hs => ?_⟩
  unfold rootPoints
  dsimp only
  obtain ⟨h1, h2⟩ := ev_window root.run root.outcome rfl m tok bal start b
    (Frame.settlementCommits root.frame root.outcome) [] true true [] 0 [] s [] [] (by rw [hs]; rfl)
    (nil_all_open _) (nil_all_open _)
  obtain ⟨M', T', hst, hM', -, hT'⟩ := coreKeep root.run root.outcome rfl m tok bal start b
    (Frame.settlementCommits root.frame root.outcome) [] true true [] 0 [] s [] [] (by rw [hs]; rfl)
    (nil_all_open _) (nil_all_open _)
  have hT0 : T' = [] := List.map_eq_nil_iff.mp hT'
  subst hT0
  rw [List.append_nil] at hst
  obtain ⟨x, hx⟩ := hout
  rw [Frame.Run.events]
  refine along_append _ _ s h1 (along_cons (fun y _ e he => ?_) trivial) (fun lp y hlp hy e he => ?_)
  · rw [arrive_drop_markers m tok bal start (by rw [hst]; exact hM') rfl rfl] at he
    cases he
  · rw [List.head?_cons, Option.some.injEq] at hy
    subst hy
    have hat : e.sp.atEntry = true := by rw [hst] at he; exact hM' e he
    obtain ⟨hwin, -, hres⟩ := h2 lp hlp e he hat
    obtain ⟨res, hr, hw⟩ := hres x hx
    refine .inr ⟨hwin, fun _ => .inr (.inl ⟨res, hr, ?_⟩)⟩
    show (exitWorld? root.outcome).getD root.running.state.world = _
    rw [hx, exitWorld?_ok, Option.getD_some]
    exact hw

theorem winSeg_top (b : Nat) (run : TopLevel.Result)
    (h : ∀ root, run.execution? = some root → ∃ x, root.outcome = .ok x) :
    WinSeg m tok bal start (topPoints b run) := by
  cases run with
  | refused _ => exact winSeg_nil m tok bal start
  | frame f refund top =>
    unfold topPoints
    refine winSeg_append m tok bal start (A := [_]) (winSeg_neutral m tok bal start ⟨rfl, rfl, rfl⟩) ?_
    cases hr : top.root with
    | some r =>
      refine winSeg_root m tok bal start b _ (h _ ?_)
      simp only [TopLevel.Result.execution?, hr, Option.map_some]
    | none => exact winSeg_neutral m tok bal start ⟨rfl, rfl, rfl⟩

theorem winSeg_tx (b : Nat) (run : Transaction.Result)
    (h : ∀ root, run.messageResult.execution? = some root → ∃ x, root.outcome = .ok x) :
    WinSeg m tok bal start (txPoints b run) := by
  unfold txPoints
  dsimp only
  refine winSeg_append m tok bal start (A := [_]) (winSeg_neutral m tok bal start ⟨rfl, rfl, rfl⟩)
    (winSeg_append m tok bal start (A := [_]) (winSeg_neutral m tok bal start ⟨rfl, rfl, rfl⟩) ?_)
  refine winSeg_append m tok bal start (winSeg_append m tok bal start (winSeg_append m tok bal start
    (winSeg_top m tok bal start b _ h) (winSeg_neutrals m tok bal start _ ?_)) (winSeg_neutrals m tok bal start _ ?_))
    (winSeg_neutrals m tok bal start _ ?_)
  · intro pt hpt
    rcases List.mem_cons.mp hpt with rfl | hpt
    · exact ⟨rfl, rfl, rfl⟩
    · rw [List.mem_singleton] at hpt
      rw [hpt]
      exact ⟨rfl, rfl, rfl⟩
  · intro pt hpt
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt
    exact ⟨rfl, rfl, rfl⟩
  · intro pt hpt
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt
    exact ⟨rfl, rfl, rfl⟩

theorem winSeg_ops (b : Nat) :
    ∀ (rs : List Body.OperationResult) (σ : State),
      (∀ op ∈ rs, ∀ root, op.execution? = some root → ∃ x, root.outcome = .ok x) →
        WinSeg m tok bal start (opsPoints b σ rs)
  | [], _, _ => by rw [opsPoints]; exact winSeg_nil m tok bal start
  | r :: rs, σ, h => by
    rw [opsPoints]
    refine winSeg_append m tok bal start ?_ (winSeg_ops b rs _ fun op hop => h op (List.mem_cons_of_mem _ hop))
    have hr := h r List.mem_cons_self
    cases r with
    | systemCall _ _ sr =>
      unfold opPoints sysPoints
      exact winSeg_append m tok bal start (A := [_]) (winSeg_neutral m tok bal start ⟨rfl, rfl, rfl⟩)
        (winSeg_top m tok bal start b _ hr)
    | requestCall _ _ _ sr =>
      unfold opPoints sysPoints
      exact winSeg_append m tok bal start (A := [_]) (winSeg_neutral m tok bal start ⟨rfl, rfl, rfl⟩)
        (winSeg_top m tok bal start b _ hr)
    | transaction run => exact winSeg_tx m tok bal start b run hr
    | withdrawals _ ws =>
      unfold opPoints
      exact winSeg_neutrals m tok bal start _ fun pt hpt => by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt
        exact ⟨rfl, rfl, rfl⟩
    | rewards => exact winSeg_neutral m tok bal start ⟨rfl, rfl, rfl⟩
    | depositRequests => exact winSeg_nil m tok bal start
    | buildAccessList => exact winSeg_nil m tok bal start
    | checkAccessListLimit => exact winSeg_nil m tok bal start

theorem winSeg_flatMap {α : Type} (f : α → List Point) : ∀ (L : List α), (∀ x ∈ L, WinSeg m tok bal start (f x)) →
    WinSeg m tok bal start (L.flatMap f)
  | [], _ => winSeg_nil m tok bal start
  | x :: L, h => by
    rw [List.flatMap_cons]
    exact winSeg_append m tok bal start (h x List.mem_cons_self)
      (winSeg_flatMap f L fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem winSeg_history (hist : History) : WinSeg m tok bal start hist.points := by
  unfold History.points
  refine winSeg_append m tok bal start (A := [_]) (winSeg_neutral m tok bal start ⟨rfl, rfl, rfl⟩)
    (winSeg_flatMap m tok bal start _ _ fun x _ => ?_)
  exact winSeg_append m tok bal start (winSeg_ops m tok bal start _ _ _ fun op hop root hr =>
    (kept_fault_free x.1 root (List.mem_filterMap.mpr ⟨op, hop, hr⟩)).1)
    (winSeg_neutral m tok bal start ⟨rfl, rfl, rfl⟩)

end Lift

/-- **The step of a history while a scan entry is open.** For any holder, token address, balance
reader and start: when an entry is open on the scan's stack at a place `j`, the point at `j` is in
the window of the entry's spawn, and so is the point at `j + 1` unless it is an undoing. -/
theorem scan_window (m tok : Address) (bal : World → Nat) (start : Nat) (hist : History) (j : hist.Place)
    (pt : Point) (e : Open) (hnext : hist.points[j.val + 1]? = some pt)
    (he : e ∈ (scanAt m tok bal start hist.points j.val).stack) :
    InWindow e.sp (hist.pt j) ∧ (pt.restored = false → InWindow e.sp pt) := by
  have hq : WinQ [] (scanAt m tok bal start hist.points j.val) (hist.pt j) pt :=
    along_get hist.points ({} : Scan) ((winSeg_history m tok bal start hist).2 {} rfl) j.val (hist.pt j) pt
      (getElem?_pt hist j) hnext
  rcases hq e he with h | h
  · rw [List.map_nil] at h
    cases h
  · exact h

/-! ## A static child's window keeps the checkpoint's storage -/

/-- Every point of a static frame's events keeps the storage the frame was entered with. -/
theorem static_points_storage : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (out : Except Fault Frame.Exit) (he : e = .exit out), StaticStart r →
    ∀ (b : Nat) (c : Bool) (o : List (List Address)) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
      (counter : Nat), ∀ pt ∈ eventPoints b c o (Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter),
        ∀ a, (pt.world.state.get a).storage = (r.state.world.state.get a).storage := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he _ b c o path kept fs enc counter pt hpt a
    cases he
    rw [Frame.Run.eventsFrom, eventPoints, eventPoints, List.mem_singleton] at hpt
    subst hpt
    rfl
  | @next r pc st e hs rest ih =>
    intro out he hss b c o path kept fs enc counter pt hpt a
    subst he
    have h1 := static_step_sk (out := .next pc st) hss.1 hs
    rw [Frame.Run.eventsFrom, eventPoints] at hpt
    rcases List.mem_cons.mp hpt with rfl | hpt
    · rfl
    · refine (ih out rfl ⟨hss.1, ?_⟩ b c _ path kept false enc counter pt hpt a).trans (h1.2 a)
      rcases hss.2 with h0 | hp
      · exact .inl h0
      · exact .inr (h1.1.prot hp)
  | @callDone r child pending pc result st e hs he hres rest ih =>
    intro out heq hss b c o path kept fs enc counter pt hpt a
    subst heq
    have hcs := (step_spawn_static hs hss.1).2
    have hk := static_spawn_call hs hcs
    obtain ⟨res, rfl, hw⟩ := resumeCaller_ok_world hres
    have hmid : StorageKept r.state.world st.world := by
      rw [hw]
      refine static_resume_sk hss.1 hs fun o g m w sub tr hr => ?_
      subst hr
      exact static_entry_sk hs (fun _ => hss) hcs ((enter_call_world hk).2 o g m w sub tr he)
    rw [Frame.Run.eventsFrom, eventPoints] at hpt
    rcases List.mem_cons.mp hpt with rfl | hpt
    · rfl
    · refine (ih out rfl ⟨hss.1, ?_⟩ b c _ path kept false enc (counter + 1) pt hpt a).trans (hmid.2 a)
      rcases hss.2 with h0 | hp
      · exact .inl h0
      · exact .inr (hmid.1.prot hp)
  | @callRan r child pending pc cr raw st e hs he run hres rest ihc ih =>
    intro out heq hss b c o path kept fs enc counter pt hpt a
    subst heq
    have hcs := (step_spawn_static hs hss.1).2
    have hk := static_spawn_call hs hcs
    have hcp := static_step_sk (out := .spawn child pending pc) hss.1 hs
    have hentry := static_entry_sk hs (fun _ => hss) hcs ((enter_call_world hk).1 _ he)
    have hcstart := static_child_start hs (fun _ => hss) hcs he
    obtain ⟨res, hres', hw⟩ := resumeCaller_ok_world hres
    have hmid : StorageKept r.state.world st.world := by
      rw [hw]
      refine static_resume_sk hss.1 hs fun o g m w sub tr hr => ?_
      subst hr
      obtain ⟨e', hraw, hsettle⟩ := Except.bind_eq_ok hres'
      rw [(settle_world hsettle).1 hk]
      exact hentry.trans (static_run_storage cr raw run hcstart e' hraw)
    rw [Frame.Run.eventsFrom, eventPoints, eventPoints_append, eventPoints] at hpt
    rcases List.mem_cons.mp hpt with rfl | hpt
    · rfl
    rcases List.mem_append.mp hpt with hpt | hpt
    · exact (ihc raw rfl hcstart b c _ _ _ true _ 0 pt hpt a).trans ((hentry.2 a).trans (hcp.2 a))
    rcases List.mem_cons.mp hpt with rfl | hpt
    · rw [(eventPoint_exit_ran b c _ _ (f := child) (cr := cr) (raw := raw) (pc := pc) (s := st) rfl).1]
      exact hmid.2 a
    · refine (ih out rfl ⟨hss.1, ?_⟩ b c _ path kept false enc (counter + 1) pt hpt a).trans (hmid.2 a)
      rcases hss.2 with h0 | hp
      · exact .inl h0
      · exact .inr (hmid.1.prot hp)
  | callDoneEnd hs he hr =>
    intro out heq _ b c o path kept fs enc counter pt hpt a
    cases heq
    rw [Frame.Run.eventsFrom, eventPoints, eventPoints, List.mem_singleton] at hpt
    subst hpt
    rfl
  | @callRanEnd r child pending pc cr raw o0 hs he run hres ihc =>
    intro out heq hss b c o path kept fs enc counter pt hpt a
    cases heq
    have hcs := (step_spawn_static hs hss.1).2
    have hk := static_spawn_call hs hcs
    have hcp := static_step_sk (out := .spawn child pending pc) hss.1 hs
    have hentry := static_entry_sk hs (fun _ => hss) hcs ((enter_call_world hk).1 _ he)
    have hcstart := static_child_start hs (fun _ => hss) hcs he
    rw [Frame.Run.eventsFrom, eventPoints, eventPoints_append, eventPoints, eventPoints] at hpt
    rcases List.mem_cons.mp hpt with rfl | hpt
    · rfl
    rcases List.mem_append.mp hpt with hpt | hpt
    · exact (ihc raw rfl hcstart b c _ _ _ true _ 0 pt hpt a).trans ((hentry.2 a).trans (hcp.2 a))
    rw [List.mem_singleton] at hpt
    subst hpt
    show ((((exitWorld? o0).getD r.state.world).state.get a).storage = _)
    rcases o0 with fault | ex
    · rfl
    · rw [exitWorld?_ok, Option.getD_some]
      obtain ⟨res, hres', hw⟩ := resumeCaller_error_world hres
      rw [hw]
      refine (static_resume_sk hss.1 hs fun o g m w sub tr hr => ?_).2 a
      subst hr
      obtain ⟨e', hraw, hsettle⟩ := Except.bind_eq_ok hres'
      rw [(settle_world hsettle).1 hk]
      exact hentry.trans (static_run_storage cr raw run hcstart e' hraw)

/-- **Every point of a static child's window keeps its checkpoint's storage**, for a child spawned
at a visit whose frame satisfies `StaticOK`. -/
theorem window_static_storage {v : Frame.Run.Visit} {sp : Spawn} (hsp : spawnOf v = some sp)
    (hok : StaticOK v.node.start) (hst : sp.child.message.context.isStatic = true) :
    ∀ pt, InWindow sp pt → ∀ a,
      (pt.world.state.get a).storage = (sp.child.checkpoint.world.state.get a).storage := by
  obtain ⟨⟨p, pc, hs⟩, hrun⟩ := spawnOf_valid hsp
  have hk := static_spawn_call hs hst
  intro pt hw a
  rcases hw with ⟨v', hsp', hw⟩ | ⟨res, hres, hw⟩ | ⟨cr, raw, t, b, c, o, path, kept, enc, counter, he, hmem⟩
  · obtain ⟨⟨p', pc', hs'⟩, -⟩ := spawnOf_valid hsp'
    rw [hw, (checkpoint_call_world hs' hk).1]
  · rw [hw]
    cases res with
    | success out gas sg w sub trail =>
      have hent : sp.child.enteredWorld = sp.child.checkpoint.world := by
        unfold Frame.enteredWorld; rw [hk]
      rw [← hent]
      exact (static_child_storage _ _ _ _ hs hok hst sp.result hrun out gas sg w sub trail hres).2 a
    | revert => rfl
    | halt => rfl
  · exact (static_points_storage t raw rfl (static_child_start hs hok hst he) b c o path kept true enc counter
      pt hmem a).trans ((static_entry_sk hs hok hst ((enter_call_world hk).1 cr he)).2 a)

/-- **A static invocation keeps all storage** (`ScanStaticKeepsStatement`). -/
theorem scan_static_keeps : ScanStaticKeepsStatement := by
  intro m tok bal start hist j pt e hnext hres hmem hst a
  obtain ⟨w1, w2⟩ := scan_window m tok bal start hist j pt e hnext hmem
  obtain ⟨-, -, prov, -⟩ := scan_frames m tok bal start hist j
  obtain ⟨-, spt, sv, hspt, hsv, hsp, -⟩ := prov e (List.mem_append_left _ hmem)
  have hlt := (List.getElem?_eq_some_iff.mp hspt).1
  have hsv' : (hist.pt ⟨e.site, hlt⟩).visit = some sv := by rw [pt_of_getElem? hspt hlt]; exact hsv
  have key := window_static_storage hsp (history_static_ok hist _ sv hsv') hst
  rw [key pt (w2 hres) a, key (hist.pt j) w1 a]

end Blanc.Chain
