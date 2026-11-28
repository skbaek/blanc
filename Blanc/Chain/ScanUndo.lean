import Blanc.Chain.ScanFramesFacts

/-!
# The scan across a child's subtree, and an undone child's return boundary

Goal `blanc-uniswap-line-v1`, unit hist-d4 (the child undo's scan lemma). Contract-neutral: any
holder `m`, token address, balance reader and start.

An entry's **core** is the entry without its allowance (`Open.core`): its site, site context, spawn
and snapshot. The scan's arrivals change an entry's allowance only (a charge, a restoration), so
across the events of a frame's run the entries below the frame's own (the enclosing calls') keep
their cores (`coreKeep`): the run's own calls push entries and their return boundaries pop them,
and the markers of calls that finished at entry are dropped at the next arrival.

At the return boundary of a child that ran code, the entry the boundary pops is the call's entry
(same core), and when the boundary is an undoing the entries below get back the allowances of the
call's snapshot, which are exactly the allowances they had at the call's site
(`restoreAllows_eq`). So after an undone child the stack is the stack below the site
(`arrive_exit_core`, `coreKeep`; at the history's places, `Blanc.Chain.undo_scan` in
`ScanUndoPlaces.lean`).
-/

namespace Blanc.Chain

open Jaune

/-! ## Cores -/

/-- An entry without its allowance. -/
def Open.core (e : Open) : Open := { e with allow := none }

theorem Open.core_sp (e : Open) : e.core.sp = e.sp := rfl

theorem Open.core_snapshot (e : Open) : e.core.snapshot = e.snapshot := rfl

theorem Open.core_site (e : Open) : e.core.site = e.site := rfl

theorem Open.core_siteCtx (e : Open) : e.core.siteCtx = e.siteCtx := rfl

theorem charge_core (f : Nat) (st : List Open) : (charge f st).map Open.core = st.map Open.core := by
  induction st with
  | nil => rfl
  | cons e es ih =>
    unfold charge
    rcases e with ⟨site, ctx, sp, allow, snap⟩
    rcases allow with _ | a
    · show Open.core _ :: (charge f es).map Open.core = _
      rw [ih]; rfl
    · rfl

theorem restoreAllows_core (snap : List (Option Nat)) (st : List Open) (h : snap.length = st.length) :
    (restoreAllows snap st).map Open.core = st.map Open.core := by
  induction st generalizing snap with
  | nil => cases snap <;> rfl
  | cons e es ih =>
    cases snap with
    | nil => cases h
    | cons a as =>
      show Open.core _ :: (restoreAllows as es).map Open.core = _
      rw [ih as (Nat.succ.inj h)]; rfl

/-- **Restoring a stack's own allowances**: entries with the cores of `T` get back `T`'s allowances,
which makes them `T`. -/
theorem restoreAllows_eq : ∀ (T es : List Open), es.map Open.core = T.map Open.core →
    restoreAllows (allows T) es = T
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | y :: ys, x :: xs, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    show { x with allow := y.allow } :: restoreAllows (allows ys) xs = y :: ys
    rw [restoreAllows_eq ys xs h.2]
    rcases x with ⟨s1, c1, sp1, a1, n1⟩
    rcases y with ⟨s2, c2, sp2, a2, n2⟩
    obtain ⟨rfl, rfl, rfl, -, rfl⟩ := Open.mk.inj h.1
    rfl

theorem chargedStack_core (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point) :
    (chargedStack bal start s pt).map Open.core = s.stack.map Open.core := by
  unfold chargedStack
  rcases s.prev with _ | w
  · rfl
  · dsimp only
    split
    · exact charge_core _ _
    · rfl

theorem map_core_split {st M T : List Open} (h : st.map Open.core = (M ++ T).map Open.core) :
    ∃ M' T', st = M' ++ T' ∧ M'.map Open.core = M.map Open.core ∧ T'.map Open.core = T.map Open.core := by
  rw [List.map_append] at h
  obtain ⟨M', T', rfl, h1, h2⟩ := List.map_eq_append_iff.mp h
  exact ⟨M', T', rfl, h1, h2⟩

theorem atEntry_of_core {L L' : List Open} (h : L.map Open.core = L'.map Open.core) (P : Bool)
    (hL' : ∀ e ∈ L', e.sp.atEntry = P) : ∀ e ∈ L, e.sp.atEntry = P := by
  intro e he
  have hm : e.core ∈ L'.map Open.core := h ▸ List.mem_map_of_mem he
  obtain ⟨e', he', hc⟩ := List.mem_map.mp hm
  rw [← Open.core_sp e, ← hc]
  exact hL' e' he'

/-- The markers above, the entries below: `takeWhile` and `dropWhile` split there. -/
theorem split_while_open : ∀ (M B : List Open), (∀ e ∈ M, e.sp.atEntry = true) →
    (∀ e ∈ B, e.sp.atEntry = false) →
    (M ++ B).takeWhile (·.sp.atEntry) = M ∧ (M ++ B).dropWhile (·.sp.atEntry) = B
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], e :: B, _, hB => by
    have he : e.sp.atEntry = false := hB e List.mem_cons_self
    refine ⟨?_, ?_⟩
    · rw [List.nil_append, List.takeWhile_cons, ite_eq_right (by rw [he]; exact Bool.false_ne_true)]
    · rw [List.nil_append, List.dropWhile_cons, ite_eq_right (by rw [he]; exact Bool.false_ne_true)]
  | e :: M, B, hM, hB => by
    have he : e.sp.atEntry = true := hM e List.mem_cons_self
    obtain ⟨h1, h2⟩ := split_while_open M B (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hB
    refine ⟨?_, ?_⟩
    · rw [List.cons_append, List.takeWhile_cons, ite_eq_left he, h1]
    · rw [List.cons_append, List.dropWhile_cons, ite_eq_left he, h2]

/-! ## One arrival -/

/-- The entry a visit's spawn opens on a stack `T`. -/
def openedAt (m tok : Address) (start pos : Nat) (v : Frame.Run.Visit) (sp : Spawn) (T : List Open) : Open :=
  { site := pos, siteCtx := v.node.start.context, sp,
    allow := if start ≤ pos then transferAmount? m tok v.node.start.context sp else none,
    snapshot := allows T }

/-- **The arrival at a visit**: the markers are closed, the entries below keep their cores, and the
visit's spawn, if any, is opened on top. -/
theorem arrive_visit_core (m tok : Address) (bal : World → Nat) (start : Nat) {s : Scan} {pt : Point}
    {v : Frame.Run.Visit} {M T : List Open} (hs : s.stack = M ++ T) (hM : ∀ e ∈ M, e.sp.atEntry = true)
    (hT : ∀ e ∈ T, e.sp.atEntry = false) (hc : pt.closes = false) (hv : pt.visit = some v) :
    ∃ M1 T1, M1.map Open.core = M.map Open.core ∧ T1.map Open.core = T.map Open.core ∧
      (∀ e ∈ T1, e.sp.atEntry = false) ∧ (arrive m tok bal start s pt).closed = M1 ∧
      (arrive m tok bal start s pt).pos = s.pos + 1 ∧
      (arrive m tok bal start s pt).stack = (match spawnOf v with
        | some sp => openedAt m tok start s.pos v sp T1 :: T1
        | none => T1) := by
  have hcs := chargedStack_core bal start s pt
  rw [hs] at hcs
  obtain ⟨M1, T1, h1, hM1, hT1⟩ := map_core_split hcs
  have hT1a := atEntry_of_core hT1 false hT
  obtain ⟨ht, hd⟩ := split_while_open M1 T1 (atEntry_of_core hM1 true hM) hT1a
  refine ⟨M1, T1, hM1, hT1, hT1a, ?_, rfl, ?_⟩
  · rw [arrive_eq]
    unfold arriveFrom
    simp only [h1, ht, hd, hc, Bool.false_eq_true, ite_false, List.append_nil]
  · rw [arrive_eq]
    unfold arriveFrom
    simp only [h1, hd, hc, hv, Bool.false_eq_true, ite_false]
    cases spawnOf v <;> rfl

/-- **The arrival at a return boundary**: the markers are closed, then the innermost entry whose
child ran code (same core as before), and the entries below keep their cores; on an undoing they get
the allowances of the closed entry's snapshot. -/
theorem arrive_exit_core (m tok : Address) (bal : World → Nat) (start : Nat) {s : Scan} {pt : Point}
    {M : List Open} {e : Open} {T : List Open} (hs : s.stack = M ++ e :: T)
    (hM : ∀ x ∈ M, x.sp.atEntry = true) (he : e.sp.atEntry = false) (hT : ∀ x ∈ T, x.sp.atEntry = false)
    (hc : pt.closes = true) (hv : pt.visit = none) :
    ∃ M1 e1 T1, M1.map Open.core = M.map Open.core ∧ e1.core = e.core ∧ T1.map Open.core = T.map Open.core ∧
      (∀ x ∈ T1, x.sp.atEntry = false) ∧
      (arrive m tok bal start s pt).closed = M1 ++ [e1] ∧ (arrive m tok bal start s pt).pos = s.pos + 1 ∧
      (arrive m tok bal start s pt).stack = (if pt.restored then restoreAllows e1.snapshot T1 else T1) := by
  have hcs := chargedStack_core bal start s pt
  rw [hs] at hcs
  obtain ⟨M1, T1', h1, hM1, hT1'⟩ := map_core_split hcs
  rw [List.map_cons] at hT1'
  obtain ⟨e1, T1, rfl, he1, hT1⟩ := List.map_eq_cons_iff.mp hT1'
  have hT1a := atEntry_of_core hT1 false hT
  have hall : ∀ x ∈ e1 :: T1, x.sp.atEntry = false := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [← Open.core_sp, he1]; exact he
    · exact hT1a x hx
  obtain ⟨ht, hd⟩ := split_while_open M1 (e1 :: T1) (atEntry_of_core hM1 true hM) hall
  refine ⟨M1, e1, T1, hM1, he1, hT1, hT1a, ?_, rfl, ?_⟩
  · rw [arrive_eq]
    unfold arriveFrom
    simp only [h1, ht, hd, hc, ite_true]
  · rw [arrive_eq]
    unfold arriveFrom
    simp only [h1, hd, hc, hv, ite_true]

/-! ## Across a frame's events -/

/-- **What a frame's events leave of the stack** (any reading of its events): from markers above
entries whose children ran code, the frame's points end with markers above entries with the same
cores as those it started on. -/
def CoreKeep {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) : Prop :=
  ∀ (m tok : Address) (bal : World → Nat) (start b : Nat) (c : Bool) (path : List Nat) (kept fs : Bool)
    (enc : List CallContext) (counter : Nat) (o : List (List Address)) (s : Scan) (M T : List Open),
    s.stack = M ++ T → (∀ e ∈ M, e.sp.atEntry = true) → (∀ e ∈ T, e.sp.atEntry = false) →
    ∃ M' T', ((eventPoints b c o (Frame.Run.eventsFrom t path kept fs enc counter)).foldl
        (arrive m tok bal start) s).stack = M' ++ T' ∧ (∀ e ∈ M', e.sp.atEntry = true) ∧
      (∀ e ∈ T', e.sp.atEntry = false) ∧ T'.map Open.core = T.map Open.core

theorem nil_all_open (P : Open → Prop) : ∀ e ∈ ([] : List Open), P e := fun _ h => nomatch h

/-- After a child's events, its return boundary pops the call's entry and leaves the entries below
with their cores. -/
theorem exit_after_child (m tok : Address) (bal : World → Nat) (start : Nat) {S : Scan} {pt : Point}
    {Mc Tc T1 : List Open} {e : Open} (hS : S.stack = Mc ++ Tc) (hMc : ∀ x ∈ Mc, x.sp.atEntry = true)
    (hTc : ∀ x ∈ Tc, x.sp.atEntry = false) (hcore : Tc.map Open.core = (e :: T1).map Open.core)
    (hsnap : e.snapshot = allows T1) (hc : pt.closes = true) (hv : pt.visit = none) :
    ∃ M1 e1, e1.core = e.core ∧ (arrive m tok bal start S pt).closed = M1 ++ [e1] ∧
      (∀ x ∈ M1, x.sp.atEntry = true) ∧
      (∀ x ∈ (arrive m tok bal start S pt).stack, x.sp.atEntry = false) ∧
      (arrive m tok bal start S pt).stack.map Open.core = T1.map Open.core ∧
      (pt.restored = true → (arrive m tok bal start S pt).stack = T1) := by
  rw [List.map_cons] at hcore
  obtain ⟨e', es, rfl, he', hes⟩ := List.map_eq_cons_iff.mp hcore
  have he'a : e'.sp.atEntry = false := hTc e' List.mem_cons_self
  obtain ⟨M1, e1, T1', hM1, he1, hT1', hT1'a, hcl, -, hst⟩ := arrive_exit_core m tok bal start hS hMc he'a
    (fun x hx => hTc x (List.mem_cons_of_mem _ hx)) hc hv
  have hsn : e1.snapshot = allows T1 := by
    rw [← Open.core_snapshot, he1, he', Open.core_snapshot, hsnap]
  have hcT : T1'.map Open.core = T1.map Open.core := hT1'.trans hes
  have hlen : (allows T1).length = T1'.length := by
    have := congrArg List.length hcT
    rw [List.length_map, List.length_map] at this
    unfold allows; rw [List.length_map, this]
  refine ⟨M1, e1, he1.trans he', hcl, atEntry_of_core hM1 true hMc, ?_, ?_, ?_⟩
  · rw [hst]
    split
    · intro x hx
      have hm : x.core ∈ T1'.map Open.core := by
        rw [← restoreAllows_core _ _ (hsn ▸ hlen)]; exact List.mem_map_of_mem hx
      obtain ⟨y, hy, hyc⟩ := List.mem_map.mp hm
      rw [← Open.core_sp x, ← hyc]; exact hT1'a y hy
    · exact hT1'a
  · rw [hst]
    split
    · rw [hsn, restoreAllows_core _ _ hlen, hcT]
    · exact hcT
  · intro hr
    rw [hst, ite_eq_left hr, hsn]
    exact restoreAllows_eq T1 T1' hcT

theorem coreKeep : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
    (he : e = .exit out), CoreKeep (he ▸ t) := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | @halt r0 o0 hs =>
    intro out he
    cases he
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .halt hs⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1) hs0 hM hT rfl rfl
    exact ⟨[], T1, by rw [eventPoints, eventPoints, List.foldl_cons, List.foldl_nil, hst]; rfl,
      nil_all_open _, hT1a, hT1⟩
  | @next r0 pc0 st0 e0 hs rest ih =>
    intro out he
    cases he
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .next hs rest⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1) hs0 hM hT rfl rfl
    obtain ⟨M', T', h1, h2, h3, h4⟩ := ih out rfl m tok bal start b c path kept false enc counter _ _ [] T1
      (by rw [hst]; rfl) (nil_all_open _) hT1a
    exact ⟨M', T', by rw [eventPoints, List.foldl_cons]; exact h1, h2, h3, h4.trans hT1⟩
  | @callDone r0 ch0 pd0 pc0 res0 st0 e0 hs he hr rest ih =>
    intro out heq
    cases heq
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .callDone hs he hr rest⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1)
      hs0 hM hT rfl rfl
    obtain ⟨M', T', h1, h2, h3, h4⟩ := ih out rfl m tok bal start b c path kept false enc (counter + 1) _ _ [_] T1
      (by rw [hst]; rfl) (fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; rfl) hT1a
    exact ⟨M', T', by rw [eventPoints, List.foldl_cons]; exact h1, h2, h3, h4.trans hT1⟩
  | @callRan r0 f pend pc cr raw st e0 hs he child hr rest ihc ihr =>
    intro out heq
    cases heq
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .callRan hs he child hr rest⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1)
      hs0 hM hT rfl rfl
    rw [eventPoints, eventPoints_append, eventPoints, List.foldl_cons, List.foldl_append, List.foldl_cons]
    set S1 := arrive m tok bal start s (eventPoint b c o (.visit ⟨⟨_, _, .callRan hs he child hr rest⟩, path,
      kept, fs, enc⟩)).1 with hS1
    set e := openedAt m tok start s.pos ⟨⟨_, _, .callRan hs he child hr rest⟩, path, kept, fs, enc⟩
      ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩ T1
    have hall : ∀ x ∈ e :: T1, x.sp.atEntry = false := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hT1a x hx
    obtain ⟨Mc, Tc, hc1, hc2, hc3, hc4⟩ := ihc raw rfl m tok bal start b c (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0 _ S1 [] (e :: T1)
      (by rw [hst]; rfl) (nil_all_open _) hall
    obtain ⟨-, -, -, -, -, hx3, hx4, -⟩ := exit_after_child m tok bal start (pt := (eventPoint b c _
      (.exit ⟨⟨_, _, .callRan hs he child hr rest⟩, path, kept, fs, enc⟩)).1) hc1 hc2 hc3 hc4 rfl rfl rfl
    obtain ⟨M', T', h1, h2, h3, h4⟩ := ihr out rfl m tok bal start b c path kept false enc (counter + 1) _ _ []
      _ rfl (nil_all_open _) hx3
    exact ⟨M', T', h1, h2, h3, h4.trans (hx4.trans hT1)⟩
  | @callDoneEnd r0 ch0 pd0 pc0 res0 o0 hs he hr =>
    intro out heq
    cases heq
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .callDoneEnd hs he hr⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1)
      hs0 hM hT rfl rfl
    exact ⟨[_], T1, by rw [eventPoints, eventPoints, List.foldl_cons, List.foldl_nil, hst]; rfl,
      fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; rfl, hT1a, hT1⟩
  | @callRanEnd r0 f pend pc cr raw out0 hs he child hr ihc =>
    intro out heq
    cases heq
    intro m tok bal start b c path kept fs enc counter o s M T hs0 hM hT
    rw [Frame.Run.eventsFrom]
    obtain ⟨M1, T1, -, hT1, hT1a, -, -, hst⟩ := arrive_visit_core m tok bal start
      (v := ⟨⟨_, _, .callRanEnd hs he child hr⟩, path, kept, fs, enc⟩) (pt := (eventPoint b c o (.visit _)).1)
      hs0 hM hT rfl rfl
    rw [eventPoints, eventPoints_append, eventPoints, eventPoints, List.foldl_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    set S1 := arrive m tok bal start s (eventPoint b c o (.visit ⟨⟨_, _, .callRanEnd hs he child hr⟩, path,
      kept, fs, enc⟩)).1 with hS1
    set e := openedAt m tok start s.pos ⟨⟨_, _, .callRanEnd hs he child hr⟩, path, kept, fs, enc⟩
      ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩ T1
    have hall : ∀ x ∈ e :: T1, x.sp.atEntry = false := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hT1a x hx
    obtain ⟨Mc, Tc, hc1, hc2, hc3, hc4⟩ := ihc raw rfl m tok bal start b c (path ++ [counter])
      false true (r0.context :: enc) 0 _ S1 [] (e :: T1) (by rw [hst]; rfl) (nil_all_open _) hall
    obtain ⟨-, -, -, -, -, hx3, hx4, -⟩ := exit_after_child m tok bal start (pt := (eventPoint b c _
      (.exit ⟨⟨_, _, .callRanEnd hs he child hr⟩, path, kept, fs, enc⟩)).1) hc1 hc2 hc3 hc4 rfl rfl rfl
    exact ⟨[], _, rfl, nil_all_open _, hx3, hx4.trans hT1⟩

end Blanc.Chain
