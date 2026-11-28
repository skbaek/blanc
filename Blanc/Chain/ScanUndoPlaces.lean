import Blanc.Chain.ScanUndo
import Blanc.Chain.ScanAllow
import Blanc.Chain.SpineBridgeFacts
import Blanc.Chain.SiteFacts

/-!
# An undone child's return boundary, at the places of a history

Goal `blanc-uniswap-line-v1`, unit hist-d4 (the child undo's scan lemma, place level).
Contract-neutral.

* `exit_site` (events): a return boundary `.exit w` that is kept (its caller kept and its root
  committing) closes a call `w` whose child ran code and after which the caller resumed
  (`callRan`): the events before it end with `w`'s visit and then exactly the child's events. A
  boundary closing a `callRanEnd` call is never kept: its caller does not finish.
* `eventsFrom_kept`: an event of a frame's events is kept only if the frame is.
* `undo_scan` (places): at a kept place `b` that is a return boundary reached by an undoing, the
  call's site is a kept place `a < b`, every place strictly between is unkept, the frames open at
  `b` are those open at `a`, and the scan at `b` holds exactly the entries below the site's own
  (allowances included), having just closed the site's entry (same core) after markers.
-/

namespace Blanc.Chain

open Jaune

/-- The kept flag an event carries: a visit's own, a return boundary's caller's. -/
def eventKept : Frame.Run.Event → Bool
  | .visit v => v.kept
  | .exit c => c.kept

/-- **An event is kept only in a kept frame.** -/
theorem eventsFrom_kept : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (out : Except Fault Frame.Exit) (he : e = .exit out) (path : List Nat) (kept fs : Bool)
    (enc : List CallContext) (counter : Nat) (ev : Frame.Run.Event),
    ev ∈ Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter → eventKept ev = true → kept = true := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he path kept fs enc counter ev hev hk
    cases he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_singleton.mp hev with rfl
    exact hk
  | next hs rest ih =>
    intro out he path kept fs enc counter ev hev hk
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hk
    · exact ih out rfl path kept false enc counter ev hev hk
  | callDone hs he' hr rest ih =>
    intro out he path kept fs enc counter ev hev hk
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hk
    · exact ih out rfl path kept false enc (counter + 1) ev hev hk
  | callRan hs he' child hr rest ihc ih =>
    intro out he path kept fs enc counter ev hev hk
    subst he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hk
    rcases List.mem_append.mp hev with hev | hev
    · exact (Bool.and_eq_true_iff.mp (ihc _ rfl _ _ _ _ _ ev hev hk)).1
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hk
    · exact ih out rfl path kept false enc (counter + 1) ev hev hk
  | callDoneEnd hs he' hr =>
    intro out he path kept fs enc counter ev hev hk
    cases he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_singleton.mp hev with rfl
    exact hk
  | callRanEnd hs he' child hr ihc =>
    intro out he path kept fs enc counter ev hev hk
    cases he
    rw [Frame.Run.eventsFrom] at hev
    rcases List.mem_cons.mp hev with rfl | hev
    · exact hk
    rcases List.mem_append.mp hev with hev | hev
    · exact absurd (ihc _ rfl _ _ _ _ _ ev hev hk) Bool.false_ne_true
    rcases List.mem_singleton.mp hev with rfl
    exact hk

/-- What `exit_site` finds before a kept return boundary `.exit w`. -/
def ExitSite (w : Frame.Run.Visit) (pre : List Frame.Run.Event) : Prop :=
  ∃ (pre0 : List Frame.Run.Event) (f : Frame) (cr : Frame.Running) (raw : Except Fault Frame.Exit) (pc : Nat) (st : Frame.State)
    (cn : Frame.Run.Node) (cnt : Nat),
    w.node.head = .callRan f cr raw pc st ∧ cn.start = cr ∧ cn.exit = raw ∧
    pre = pre0 ++ .visit w :: Frame.Run.eventsFrom cn.run (w.path ++ [cnt])
      (w.kept && Frame.settlementCommits f raw) true (w.node.start.context :: w.enclosing) 0

theorem ExitSite.cons {w : Frame.Run.Visit} {pre : List Frame.Run.Event} (x : Frame.Run.Event)
    (h : ExitSite w pre) : ExitSite w (x :: pre) := by
  obtain ⟨pre0, f, cr, raw, pc, st, cn, cnt, h1, h2, h3, h4⟩ := h
  exact ⟨x :: pre0, f, cr, raw, pc, st, cn, cnt, h1, h2, h3, by rw [h4, List.cons_append]⟩

theorem ExitSite.append {w : Frame.Run.Visit} {pre : List Frame.Run.Event} (A : List Frame.Run.Event)
    (h : ExitSite w pre) : ExitSite w (A ++ pre) := by
  obtain ⟨pre0, f, cr, raw, pc, st, cn, cnt, h1, h2, h3, h4⟩ := h
  exact ⟨A ++ pre0, f, cr, raw, pc, st, cn, cnt, h1, h2, h3, by rw [h4, List.append_assoc]⟩

/-- **The site of a kept return boundary** (events): for the events of a frame that finishes
whenever it and its root are kept, a return boundary `.exit w` with `w` kept and the root
committing closes a `callRan` call `w`, whose visit and then the child's events come just before. -/
theorem exit_site : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (out : Except Fault Frame.Exit) (he : e = .exit out) (c : Bool) (path : List Nat) (kept fs : Bool)
    (enc : List CallContext) (counter : Nat), ((kept && c) = true → Frame.rawFinished out = true) →
    ∀ (pre post : List Frame.Run.Event) (w : Frame.Run.Visit),
    Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter = pre ++ .exit w :: post →
    (w.kept && c) = true → ExitSite w pre := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he c path kept fs enc counter _ pre post w hl _
    cases he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', -, h⟩
    · cases hx
    · rcases pre' with _ | ⟨_, _⟩ <;> cases h
  | next hs rest ih =>
    intro out he c path kept fs enc counter hk pre post w hl hw
    subst he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', rfl, h⟩
    · cases hx
    · exact (ih out rfl c path kept false enc counter hk pre' post w h.symm hw).cons _
  | callDone hs he' hr rest ih =>
    intro out he c path kept fs enc counter hk pre post w hl hw
    subst he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', rfl, h⟩
    · cases hx
    · exact (ih out rfl c path kept false enc (counter + 1) hk pre' post w h.symm hw).cons _
  | @callRan r0 f pend pc cr raw st e0 hs he' child hr rest ihc ih =>
    intro out he c path kept fs enc counter hk pre post w hl hw
    subst he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', rfl, h⟩
    · cases hx
    rcases split_append h with ⟨postA, hA, -⟩ | ⟨preB, rfl, hB⟩
    · refine (ihc raw rfl c _ _ true _ 0 (fun h2 => ?_) pre' postA w hA hw).cons _
      rw [Bool.and_assoc, Bool.and_comm (Frame.settlementCommits f raw), ← Bool.and_assoc] at h2
      exact Frame.raw_commits_of_settlementCommits (Bool.and_eq_true_iff.mp h2).2
    · rcases split_cons hB.symm with ⟨rfl, hx, -⟩ | ⟨preB', rfl, h2⟩
      · cases hx
        exact ⟨[], f, cr, raw, pc, st, ⟨cr, raw, child⟩, counter, rfl, rfl, rfl, by rw [List.append_nil]; rfl⟩
      · have := (ih out rfl c path kept false enc (counter + 1) hk preB' post w h2.symm hw)
        exact ((this.cons _).append _).cons _
  | callDoneEnd hs he' hr =>
    intro out he c path kept fs enc counter _ pre post w hl _
    cases he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', -, h⟩
    · cases hx
    · rcases pre' with _ | ⟨_, _⟩ <;> cases h
  | @callRanEnd r0 f pend pc cr raw o0 hs he' child hr ihc =>
    intro out he c path kept fs enc counter hk pre post w hl hw
    cases he
    rw [Frame.Run.eventsFrom] at hl
    rcases split_cons hl.symm with ⟨-, hx, -⟩ | ⟨pre', rfl, h⟩
    · cases hx
    rcases split_append h with ⟨postA, hA, -⟩ | ⟨preB, rfl, hB⟩
    · exact (ihc raw rfl c _ _ true _ 0 (fun h2 => by simp only [Bool.false_and] at h2; cases h2)
        pre' postA w hA hw).cons _
    · rcases split_cons hB.symm with ⟨rfl, hx, -⟩ | ⟨preB', -, h2⟩
      · cases hx
        have hf := hk hw
        rw [resumeCaller_error_raw hr] at hf
        cases hf
      · rcases preB' with _ | ⟨_, _⟩ <;> cases h2

/-! ## Return boundaries lie in roots -/

/-- Every return boundary of `L` is the point of an exit event of a root `L` contains. -/
def ExitsInRoots (L : List Point) : Prop :=
  ∀ (j : Nat) (pt : Point), L[j]? = some pt → pt.closes = true →
    ∃ X Y b root, L = X ++ rootPoints b root ++ Y ∧ X.length ≤ j ∧
      ∃ w, (Frame.Run.events root.run)[j - X.length]? = some (Frame.Run.Event.exit w) ∧
        ∃ o, pt = (eventPoint b (Frame.settlementCommits root.frame root.outcome) o (.exit w)).1

theorem eir_nil : ExitsInRoots [] := fun j pt h => by
  rw [List.getElem?_nil] at h; cases h

theorem eir_of_none {L : List Point} (h : ∀ pt ∈ L, pt.closes = false) : ExitsInRoots L := by
  intro j pt hj hv
  rw [h pt (List.mem_of_getElem? hj)] at hv
  cases hv

theorem eir_append {A B : List Point} (hA : ExitsInRoots A) (hB : ExitsInRoots B) :
    ExitsInRoots (A ++ B) := by
  intro j pt hj hv
  by_cases hl : j < A.length
  · rw [List.getElem?_append_left hl] at hj
    obtain ⟨X, Y, b, root, hA', h1, h2, h3⟩ := hA j pt hj hv
    exact ⟨X, Y ++ B, b, root, by rw [hA']; simp only [List.append_assoc], h1, h2, h3⟩
  · rw [List.getElem?_append_right (by omega)] at hj
    obtain ⟨X, Y, b, root, hB', h1, w, h2, h3⟩ := hB (j - A.length) pt hj hv
    refine ⟨A ++ X, Y, b, root, by rw [hB']; simp only [List.append_assoc], ?_, w, ?_, h3⟩
    · rw [List.length_append]; omega
    · rw [List.length_append, show j - (A.length + X.length) = j - A.length - X.length by omega]
      exact h2

theorem eir_cons_none {pt : Point} {L : List Point} (hp : pt.closes = false) (h : ExitsInRoots L) :
    ExitsInRoots (pt :: L) := by
  rw [← List.singleton_append]
  exact eir_append (eir_of_none fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hp) h

theorem eir_flatMap {α : Type} (f : α → List Point) :
    ∀ (l : List α), (∀ x ∈ l, ExitsInRoots (f x)) → ExitsInRoots (l.flatMap f)
  | [], _ => by rw [List.flatMap_nil]; exact eir_nil
  | x :: l, h => by
    rw [List.flatMap_cons]
    exact eir_append (h x (List.mem_cons_self ..)) (eir_flatMap f l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem eir_rootPoints (b : Nat) (root : Root) : ExitsInRoots (rootPoints b root) := by
  intro j pt hj hv
  unfold rootPoints at hj
  dsimp only at hj
  by_cases hl : j < (eventPoints b (Frame.settlementCommits root.frame root.outcome) []
      (Frame.Run.events root.run)).length
  · rw [List.getElem?_append_left hl] at hj
    obtain ⟨o', e, he, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hj
    cases e with
    | visit v => cases hv
    | exit w =>
      refine ⟨[], [], b, root, by rw [List.nil_append, List.append_nil], Nat.zero_le _, w, ?_, o', rfl⟩
      rw [List.length_nil, Nat.sub_zero]
      exact he
  · rw [List.getElem?_append_right (by omega)] at hj
    have hm := List.mem_of_getElem? hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> cases hv

theorem eir_topPoints (b : Nat) (run : TopLevel.Run) : ExitsInRoots (topPoints b run) := by
  cases run with
  | refused => exact eir_nil
  | frame f refund top =>
    unfold topPoints
    refine eir_cons_none rfl ?_
    cases top.root with
    | some r => exact eir_rootPoints b _
    | none => exact eir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl

theorem eir_txPoints (b : Nat) (run : TransactionRun) : ExitsInRoots (txPoints b run) := by
  unfold txPoints
  dsimp only
  refine eir_cons_none rfl (eir_cons_none rfl ?_)
  refine eir_append (eir_append (eir_append (eir_topPoints b _) ?_) ?_) ?_
  · exact eir_of_none fun pt hpt => by
      rcases List.mem_cons.mp hpt with rfl | hpt
      · rfl
      rcases List.mem_singleton.mp hpt with rfl
      rfl
  · exact eir_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
  · exact eir_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl

theorem eir_opsPoints (b : Nat) :
    ∀ (rs : List BodyOperationRun) (σ : State), ExitsInRoots (opsPoints b σ rs)
  | [], _ => by rw [opsPoints]; exact eir_nil
  | r :: rs, σ => by
    rw [opsPoints]
    refine eir_append ?_ (eir_opsPoints b rs _)
    cases r with
    | systemCall _ _ sr =>
      unfold opPoints sysPoints
      exact eir_cons_none rfl (eir_topPoints b _)
    | requestCall _ _ _ sr =>
      unfold opPoints sysPoints
      exact eir_cons_none rfl (eir_topPoints b _)
    | transaction run => exact eir_txPoints b run
    | withdrawals _ ws =>
      unfold opPoints
      exact eir_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
    | rewards =>
      unfold opPoints
      exact eir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl
    | depositRequests => exact eir_nil
    | buildAccessList => exact eir_nil
    | checkAccessListLimit => exact eir_nil


/-- **Every return boundary lies in a root's event points.** -/
theorem exit_in_root (hist : History) (j : Nat) (pt : Point) (hj : hist.points[j]? = some pt)
    (hc : pt.closes = true) :
    ∃ X Y b root, hist.points = X ++ rootPoints b root ++ Y ∧ X.length ≤ j ∧
      ∃ w, (Frame.Run.events root.run)[j - X.length]? = some (Frame.Run.Event.exit w) ∧
        ∃ o, pt = (eventPoint b (Frame.settlementCommits root.frame root.outcome) o (.exit w)).1 := by
  have h : ExitsInRoots hist.points := by
    unfold History.points
    rw [← List.singleton_append]
    refine eir_append (eir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl) ?_
    refine eir_flatMap _ _ fun x _ => ?_
    exact eir_append (eir_opsPoints _ _ _)
      (eir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl)
  exact h j pt hj hc

theorem eventPoints_length (b : Nat) (c : Bool) :
    ∀ (o : List (List Address)) (E : List Frame.Run.Event), (eventPoints b c o E).length = E.length
  | _, [] => rfl
  | o, e :: E => by rw [eventPoints, List.length_cons, List.length_cons, eventPoints_length]

/-- A kept event point is a kept event of a committing root. -/
theorem eventPoint_kept (b : Nat) (c : Bool) (o : List (List Address)) (ev : Frame.Run.Event)
    (h : (eventPoint b c o ev).1.kept = true) : eventKept ev = true ∧ c = true := by
  cases ev with
  | visit v => exact Bool.and_eq_true_iff.mp h
  | exit w =>
    unfold eventPoint at h
    dsimp only at h
    split at h
    · exact Bool.and_eq_true_iff.mp h
    · exact Bool.and_eq_true_iff.mp h
    · cases h

/-- Every scan state along a history's points is markers above entries whose children ran code. -/
theorem scan_split (m tok : Address) (bal : World → Nat) (start : Nat) (hist : History) (n : Nat) :
    ∃ M T, ((hist.points.take n).foldl (arrive m tok bal start) {}).stack = M ++ T ∧
      (∀ e ∈ M, e.sp.atEntry = true) ∧ (∀ e ∈ T, e.sp.atEntry = false) := by
  have key : ∀ st : List Open, (∀ e ∈ st.tail, e.sp.atEntry = false) →
      ∃ M T, st = M ++ T ∧ (∀ e ∈ M, e.sp.atEntry = true) ∧ (∀ e ∈ T, e.sp.atEntry = false) := by
    intro st h
    rcases st with _ | ⟨e, es⟩
    · exact ⟨[], [], rfl, nil_all_open _, nil_all_open _⟩
    · cases he : e.sp.atEntry
      · exact ⟨[], e :: es, rfl, nil_all_open _, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact he
          · exact h x hx⟩
      · exact ⟨[e], es, rfl, fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact he, h⟩
  rcases n with _ | j
  · exact ⟨[], [], rfl, nil_all_open _, nil_all_open _⟩
  by_cases hj : j < hist.points.length
  · obtain ⟨-, h2, -, -⟩ := scan_frames m tok bal start hist ⟨j, hj⟩
    exact key _ h2
  · have hl : hist.points.length ≠ 0 := by unfold History.points; simp only [List.length_cons]; omega
    have hlt : hist.points.length - 1 < hist.points.length := by omega
    obtain ⟨-, h2, -, -⟩ := scan_frames m tok bal start hist ⟨_, hlt⟩
    have ht : hist.points.take (j + 1) = hist.points.take (hist.points.length - 1 + 1) := by
      rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
    rw [ht]
    exact key _ h2


/-- A return boundary is no tip and no visit. -/
theorem exit_point_shape (hist : History) (j : Nat) (pt : Point) (hj : hist.points[j]? = some pt)
    (hc : pt.closes = true) : pt.tip = false ∧ pt.visit = none := by
  obtain ⟨-, -, -, -, -, -, -, w, -, o, rfl⟩ := exit_in_root hist j pt hj hc
  unfold eventPoint
  dsimp only
  split <;> exact ⟨rfl, rfl⟩

/-! ## The call and return, at the places -/

/-- At a kept return the scan closes precisely the returning call's entry after its markers.
All intervening places are descendants of the call site. A restored return restores the prior
allowances and all intervening places are unkept. -/
theorem kept_return_scan (m tok : Address) (bal : World → Nat) (start : Nat) (hist : History)
    (b : hist.Place) (hc : (hist.pt b).closes = true) (hk : (hist.pt b).kept = true) :
    ∃ (a : hist.Place) (w : Frame.Run.Visit) (f : Frame) (cr : Frame.Running) (raw : Except Fault Frame.Exit)
      (pc : Nat) (st : Frame.State),
      a < b ∧ (hist.pt a).visit = some w ∧ w.node.head = .callRan f cr raw pc st ∧
      (hist.pt b).restored = !Frame.settlementCommits f raw ∧ (hist.pt a).kept = true ∧
      hist.world b = st.world ∧ (hist.pt b).openFrames = (hist.pt a).openFrames ∧
      (hist.pt b).path = some w.path ∧
      (∀ j : hist.Place, a < j → j < b → ∃ path, (hist.pt j).path = some path ∧ w.path.length < path.length) ∧
      ((hist.pt b).restored = true → ∀ j : hist.Place, a < j → j < b →
        (hist.pt j).kept = false ∧ (hist.pt j).tip = false ∧
        ∀ v, (hist.pt j).visit = some v → v.kept = false) ∧
      ∃ (e : Open) (T1 M1 : List Open) (e1 : Open),
        (scanAt m tok bal start hist.points a.val).stack = e :: T1 ∧
        (∀ x ∈ (scanAt m tok bal start hist.points a.val).closed, x.sp.atEntry = true) ∧
        ((hist.pt b).restored = true → (scanAt m tok bal start hist.points b.val).stack = T1) ∧
        (scanAt m tok bal start hist.points b.val).closed = M1 ++ [e1] ∧
        (∀ x ∈ M1, x.sp.atEntry = true) ∧ e1.core = e.core ∧ e.sp.atEntry = false ∧
        e1.site = a.val ∧ e1.siteCtx = w.node.start.context ∧ spawnOf w = some e1.sp ∧
        (∀ x ∈ (scanAt m tok bal start hist.points b.val).stack, x.sp.atEntry = false) := by
  obtain ⟨X, Y, bn, root, hsplit, hXle, w, hEk, o, hpt⟩ :=
    exit_in_root hist b.val (hist.pt b) (getElem?_pt hist b) hc
  set c := Frame.settlementCommits root.frame root.outcome with hcdef
  set E := Frame.Run.events root.run with hEdef
  set k := b.val - X.length with hkdef
  have hkt := eventPoint_kept bn c o (.exit w) (hpt ▸ hk)
  have hkw : (w.kept && c) = true := by
    rw [Bool.and_eq_true_iff]; exact hkt
  have hkl : k < E.length := (List.getElem?_eq_some_iff.mp hEk).1
  have hEsplit : E = E.take k ++ Frame.Run.Event.exit w :: E.drop (k + 1) := by
    rw [← (List.getElem?_eq_some_iff.mp hEk).2, ← List.drop_eq_getElem_cons hkl, List.take_append_drop]
  have hsite := exit_site root.run root.outcome rfl c [] true true [] 0
    (fun h => Frame.raw_commits_of_settlementCommits (by rw [Bool.true_and] at h; exact h))
    (E.take k) (E.drop (k + 1)) w hEsplit hkw
  obtain ⟨pre0, f, cr, raw, pc, st, cn, cnt, hhead, -, -, hpre⟩ := hsite
  set flag := w.kept && Frame.settlementCommits f raw
  set childE := Frame.Run.eventsFrom cn.run (w.path ++ [cnt]) flag true (w.node.start.context :: w.enclosing) 0
  have hklen : k = pre0.length + 1 + childE.length := by
    have := congrArg List.length hpre
    rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hkl), List.length_append, List.length_cons] at this
    omega
  -- the root's points around the call
  have hE : E = pre0 ++ Frame.Run.Event.visit w :: (childE ++ Frame.Run.Event.exit w :: E.drop (k + 1)) := by
    refine hEsplit.trans ?_
    rw [hpre]; simp only [List.append_assoc, List.cons_append]
  set o0 := outerAfter bn c [] pre0
  set o1 := (eventPoint bn c o0 (.visit w)).2
  set o2 := outerAfter bn c o1 childE
  set ptw := (eventPoint bn c o0 (.visit w)).1 with hptw
  set Pc := eventPoints bn c o1 childE with hPc
  set pte := (eventPoint bn c o2 (.exit w)).1 with hpte
  set R := eventPoints bn c (eventPoint bn c o2 (.exit w)).2 (E.drop (k + 1))
  have hroot : eventPoints bn c [] E = eventPoints bn c [] pre0 ++ ptw :: (Pc ++ pte :: R) := by
    rw [hE, eventPoints_append, eventPoints, eventPoints_append, eventPoints]
  set A := X ++ eventPoints bn c [] pre0 with hA
  obtain ⟨T, hT⟩ : ∃ T, rootPoints bn root = eventPoints bn c [] E ++ T := ⟨_, rfl⟩
  obtain ⟨Z, hpts⟩ : ∃ Z, hist.points = A ++ ptw :: (Pc ++ pte :: Z) :=
    ⟨R ++ T ++ Y, by rw [hsplit, hT, hroot]; simp only [hA, List.append_assoc, List.cons_append]⟩
  have hget : ∀ n : Nat, hist.points[n]? = (A ++ ptw :: (Pc ++ pte :: Z))[n]? := fun n => by rw [hpts]
  have hAlen : A.length = X.length + pre0.length := by
    rw [hA, List.length_append, eventPoints_length]
  have hPclen : Pc.length = childE.length := eventPoints_length _ _ _ _
  have hbv : b.val = A.length + 1 + Pc.length := by omega
  have hslt : A.length < hist.points.length := by rw [hpts]; simp only [List.length_append, List.length_cons]; omega
  let a : hist.Place := ⟨A.length, hslt⟩
  have hab : a < b := by show A.length < b.val; omega
  -- the points at `a` and `b`
  have hpa : hist.pt a = ptw := by
    apply pt_of_getElem?
    rw [hget, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
  have hpb : hist.pt b = pte := by
    have h := getElem?_pt hist b
    rw [hget b.val, hbv, List.getElem?_append_right (by omega), show A.length + 1 + Pc.length - A.length =
      Pc.length + 1 by omega, List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _),
      Nat.sub_self, List.getElem?_cons_zero] at h
    exact (Option.some.inj h).symm
  have hw1 : ptw.visit = some w := rfl
  have hw2 : ptw.closes = false := rfl
  have hw3 : ptw.kept = (w.kept && c) := rfl
  have hw4 : ptw.openFrames = w.node.start.context :: w.enclosing := rfl
  obtain ⟨e1w, e2w, e3w, e4w, -, e6w, -, -⟩ := eventPoint_exit_ran bn c o2 w hhead
  have he5 : pte.openFrames = w.node.start.context :: w.enclosing := by
    simp only [hpte, eventPoint, hhead]
  -- the scans
  have hscanA : scanAt m tok bal start hist.points a.val = arrive m tok bal start (A.foldl (arrive m tok bal start) {}) ptw := by
    unfold scanAt
    have ht : hist.points.take (A.length + 1) = A ++ [ptw] := by
      rw [hpts, show A ++ ptw :: (Pc ++ pte :: Z) = (A ++ [ptw]) ++ (Pc ++ pte :: Z) by simp only [List.append_assoc, List.singleton_append]]
      exact List.take_left' (by simp only [List.length_append, List.length_singleton])
    show (hist.points.take (A.length + 1)).foldl _ _ = _
    rw [ht, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hscanB : scanAt m tok bal start hist.points b.val =
      arrive m tok bal start (Pc.foldl (arrive m tok bal start) (scanAt m tok bal start hist.points a.val)) pte := by
    rw [hscanA]
    unfold scanAt
    have ht : hist.points.take (b.val + 1) = A ++ [ptw] ++ Pc ++ [pte] := by
      rw [hbv, hpts, show A ++ ptw :: (Pc ++ pte :: Z) = (A ++ [ptw] ++ Pc ++ [pte]) ++ Z by
        simp only [List.append_assoc, List.cons_append, List.nil_append]]
      exact List.take_left' (by simp only [List.length_append, List.length_singleton])
    rw [ht, List.foldl_append, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
      List.foldl_cons, List.foldl_nil]
  obtain ⟨M0, T0, hs0, hM0, hT0⟩ := scan_split m tok bal start hist A.length
  have hs0' : (A.foldl (arrive m tok bal start) {}).stack = M0 ++ T0 := by
    have : hist.points.take A.length = A := by rw [hpts]; exact List.take_left' rfl
    rw [this] at hs0; exact hs0
  obtain ⟨M1a, T1, hM1a, hT1, hT1a, hcla, -, hsta⟩ :=
    arrive_visit_core m tok bal start (pt := ptw) hs0' hM0 hT0 hw2 hw1
  have hsp : spawnOf w = some ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩ := by
    unfold spawnOf; rw [hhead]
  rw [hsp] at hsta
  set e := openedAt m tok start (A.foldl (arrive m tok bal start) {}).pos w
    ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩ T1
  have hall : ∀ x ∈ e :: T1, x.sp.atEntry = false := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rfl
    · exact hT1a x hx
  have hstA : (scanAt m tok bal start hist.points a.val).stack = e :: T1 := by rw [hscanA, hsta]
  obtain ⟨Mc, Tc, hc1, hc2, hc3, hc4⟩ := coreKeep cn.run cn.exit rfl m tok bal start bn c (w.path ++ [cnt])
    flag true (w.node.start.context :: w.enclosing) 0 o1 (scanAt m tok bal start hist.points a.val) [] (e :: T1)
    hstA (nil_all_open _) hall
  obtain ⟨M1, e1, he1, hcl, hM1, hstack, -, hrest⟩ := exit_after_child m tok bal start (pt := pte) hc1 hc2 hc3 hc4
    rfl e2w e3w
  have childPoint (j : hist.Place) (haj : a < j) (hjb : j < b) :
      ∃ o' ev, ev ∈ childE ∧ hist.pt j = (eventPoint bn c o' ev).1 := by
    have hjv : j.val - A.length - 1 < Pc.length := by
      have h1 : A.length < j.val := haj
      have h2 : j.val < b.val := hjb
      omega
    have h := getElem?_pt hist j
    rw [hget j.val, List.getElem?_append_right (by have : A.length < j.val := haj; omega),
      show j.val - A.length = (j.val - A.length - 1) + 1 by have : A.length < j.val := haj; omega,
      List.getElem?_cons_succ, List.getElem?_append_left hjv] at h
    obtain ⟨o', ev, hev, hpe⟩ := eventPoints_getElem bn c childE o1 _ _ h
    exact ⟨o', ev, List.mem_of_getElem? hev, hpe⟩
  refine ⟨a, w, f, cr, raw, pc, st, hab, by rw [hpa]; exact hw1, hhead, hpb ▸ e4w,
    by rw [hpa, hw3]; exact hkw, by unfold History.world; rw [hpb, e1w], by rw [hpb, hpa, he5, hw4],
    hpb ▸ e6w, ?_, ?_, e, T1, M1, e1, hstA, ?_, ?_, ?_, hM1, he1, rfl, ?_, ?_, ?_, ?_⟩
  · intro j haj hjb
    obtain ⟨o', ev, hev, hpe⟩ := childPoint j haj hjb
    have hdeep := (eventsFrom_paths cn.run _ _ _ _ _ ev hev).length_le
    rw [List.length_append, List.length_singleton] at hdeep
    exact ⟨eventPath ev, (congrArg Point.path hpe).trans (eventPoint_path _ _ _ _), by omega⟩
  · intro hres j haj hjb
    have hcom : Frame.settlementCommits f raw = false := by
      rw [hpb, e4w] at hres
      simpa only [Bool.not_eq_true'] using hres
    obtain ⟨o', ev, hev, hpe⟩ := childPoint j haj hjb
    have hevk : eventKept ev = false := by
      cases hk2 : eventKept ev
      · rfl
      · have hf := eventsFrom_kept cn.run cn.exit rfl _ _ _ _ _ ev hev hk2
        rw [Bool.and_eq_true_iff, hcom] at hf
        cases hf.2
    refine ⟨?_, ?_, fun v hv => ?_⟩
    · cases hj : (hist.pt j).kept
      · rfl
      · rw [hpe] at hj
        rw [(eventPoint_kept bn c o' ev hj).1] at hevk
        cases hevk
    · rw [hpe]
      cases ev with
      | visit v => rfl
      | exit w' => unfold eventPoint; dsimp only; split <;> rfl
    · rw [hpe] at hv
      obtain ⟨rfl, -⟩ := eventPoint_visit bn c o' ev v hv
      exact hevk
  · rw [hscanA, hcla]; exact atEntry_of_core hM1a true hM0
  · intro hres
    rw [hscanB]; exact hrest (by rw [← hpb]; exact hres)
  · rw [hscanB]; exact hcl
  · have hAeq : hist.points.take a.val = A := by
      change hist.points.take A.length = A
      rw [hpts]
      exact List.take_left' rfl
    have hpos := scanBefore_pos m tok bal start hist.points a.val (Nat.le_of_lt a.isLt)
    unfold scanBefore at hpos
    rw [hAeq] at hpos
    exact (congrArg Open.site he1).trans hpos
  · exact congrArg Open.siteCtx he1
  · rw [← Open.core_sp e1, he1, Open.core_sp e]
    exact hsp
  · rw [hscanB]
    exact hstack

/-- On an undone return, the earlier allowances are restored and the child's places are unkept. -/
theorem undo_scan (m tok : Address) (bal : World → Nat) (start : Nat) (hist : History) (b : hist.Place)
    (hc : (hist.pt b).closes = true) (hres : (hist.pt b).restored = true) (hk : (hist.pt b).kept = true) :
    ∃ (a : hist.Place) (w : Frame.Run.Visit) (f : Frame) (cr : Frame.Running) (raw : Except Fault Frame.Exit)
      (pc : Nat) (st : Frame.State),
      a < b ∧ (hist.pt a).visit = some w ∧ w.node.head = .callRan f cr raw pc st ∧
      Frame.settlementCommits f raw = false ∧ (hist.pt a).kept = true ∧
      hist.world b = st.world ∧ (hist.pt b).openFrames = (hist.pt a).openFrames ∧
      (∀ j : hist.Place, a < j → j < b → (hist.pt j).kept = false ∧ (hist.pt j).tip = false ∧
        ∀ v, (hist.pt j).visit = some v → v.kept = false) ∧
      ∃ (e : Open) (T1 M1 : List Open) (e1 : Open),
        (scanAt m tok bal start hist.points a.val).stack = e :: T1 ∧
        (∀ x ∈ (scanAt m tok bal start hist.points a.val).closed, x.sp.atEntry = true) ∧
        (scanAt m tok bal start hist.points b.val).stack = T1 ∧
        (scanAt m tok bal start hist.points b.val).closed = M1 ++ [e1] ∧
        (∀ x ∈ M1, x.sp.atEntry = true) ∧ e1.core = e.core ∧ e.sp.atEntry = false := by
  obtain ⟨a, w, f, cr, raw, pc, st, hab, hv, hhead, hr, hkept, hw, hf, _, _, hin,
    e, T, M, e1, ha, hacl, hstack, hcl, hm, he, hne, _, _, _, _⟩ := kept_return_scan m tok bal start hist b hc hk
  have hcom := hr.symm
  rw [hres, Bool.not_eq_true'] at hcom
  exact ⟨a, w, f, cr, raw, pc, st, hab, hv, hhead, hcom, hkept, hw, hf, hin hres,
    e, T, M, e1, ha, hacl, hstack hres, hcl, hm, he, hne⟩


/-! ## The world an undone child leaves -/

/-- **A call child's checkpoint is the call site's world** (state and transient storage): the call
operations write nothing before they spawn (`call_entry_world`'s first half). -/
theorem checkpoint_call_world {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}
    (hs : step r = .ok (.spawn child p pc)) (hk : child.message.kind = .call) :
    child.checkpoint.world.state = r.state.world.state ∧
      child.checkpoint.world.transientStorage = r.state.world.transientStorage := by
  obtain ⟨x, hx⟩ := step_spawn_message hs
  let R : State → TransientStorage → Prop := fun st τ =>
    st = r.state.world.state ∧ τ = r.state.world.transientStorage
  have h0 : WK R r.state := ⟨rfl, rfl⟩
  cases x with
  | call => have h := @call_open_wk R r.context r.state h0; rw [hx] at h; exact h
  | callcode => have h := @callcode_open_wk R r.context r.state h0; rw [hx] at h; exact h
  | delegatecall => have h := @delegatecall_open_wk R r.context r.state h0; rw [hx] at h; exact h
  | staticcall => have h := @staticcall_open_wk R r.context r.state h0; rw [hx] at h; exact h
  | create =>
    have h := message_create_kind r.context r.state; rw [hx] at h
    exact absurd (h.symm.trans hk) (by intro hc; cases hc)
  | create2 =>
    have h := message_create2_kind r.context r.state; rw [hx] at h
    exact absurd (h.symm.trans hk) (by intro hc; cases hc)

/-- **The world after an undone child** (H7 sharpened for calls): the resumed caller has the call
site's transient storage, and every account's storage and balance as at the site, except, for a
creation, the creator's when it holds no code (Jaune's nonce increment could then erase it). -/
theorem undo_world {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit}
    {pc : Nat} {st : Frame.State} (hh : n.head = .callRan f cr raw pc st)
    (hc : Frame.settlementCommits f raw = false) :
    st.world.transientStorage = n.start.state.world.transientStorage ∧
      ∀ x, (f.message.kind = .call ∨ x ≠ n.start.context.recipient ∨
          (n.start.state.world.state.get n.start.context.recipient).code.size ≠ 0) →
        (st.world.state.get x).storage = (n.start.state.world.state.get x).storage ∧
          (st.world.state.get x).balance = (n.start.state.world.state.get x).balance := by
  obtain ⟨h1, h2, h3⟩ := restore_skip n f cr raw pc st hh hc
  refine ⟨h1, fun x hx => ?_⟩
  rcases hx with hk | hne | hcode
  · have hsw : st.world = f.checkpoint.world :=
      ((return_keeps n.start.context.recipient n f cr raw pc st hh).2) hc
    have hsp : spawnOf (bare n) = some ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩ := by
      unfold spawnOf bare; dsimp only; rw [hh]
    obtain ⟨pend, pc', hs⟩ := spawnOf_step hsp
    have hcw := (checkpoint_call_world hs hk).1
    rw [hsw]
    show (f.checkpoint.world.state.get x).storage = _ ∧ (f.checkpoint.world.state.get x).balance = _
    rw [hcw]
    exact ⟨rfl, rfl⟩
  · rw [h2 x hne]; exact ⟨rfl, rfl⟩
  · by_cases hx : x = n.start.context.recipient
    · subst hx; exact ⟨(h3 hcode).1, (h3 hcode).2.2⟩
    · rw [h2 x hx]; exact ⟨rfl, rfl⟩

end Blanc.Chain
