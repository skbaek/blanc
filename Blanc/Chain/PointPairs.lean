import Blanc.Chain.ScanFramesFacts
import Blanc.Chain.ScanUndoPlaces

/-!
# Consecutive points of a history

Goal `blanc-uniswap-line-v1`, unit hist-d6. Contract-neutral facts about two consecutive points of a
history's points (`History.points`), proved once over the structure of the points (frame-run events,
roots, top-level runs, transactions, blocks):

* **unkept to kept only by an undoing** (`PairOK.kept`): a point that is kept and not reached by an
  undoing follows a kept point;
* **a frame's continuation** (`PairOK.frame`): a visit that does not start a frame lies in the frame
  and on the path of the point before it (the frame's previous visit, or its return boundary);
* **a step that stays in its frame** (`PairOK.stays`): after a visit whose step is a plain step or a
  call that finished at entry comes a visit that does not start a frame;
* **a halt that does not finish** (`PairOK.halts`): after a visit whose step halts its frame and the
  frame does not finish comes a point reached by an undoing, or a point never kept;
* **a step that ends its frame on a failed resumption** is never kept (`EndsUnkept`).
* **an open frame disappears from a kept point** only at its final visit, and the next point
  keeps exactly its enclosing frames (`PairOK.pops`).

`point_pairs` gives them along every history. The next-boundary lemma of the solvency induction is
built on them.
-/

namespace Blanc.Chain

open Jaune

/-! ## The facts -/

/-- The node's first step stays in its frame: a plain step, or a call that finished at entry after
which the caller resumed. -/
def StaysIn (n : Frame.Run.Node) : Bool :=
  match n.head with
  | .next .. | .callDone .. => true
  | _ => false

/-- The node's step halts its frame, and the frame does not finish. -/
def HaltsUnfinished (n : Frame.Run.Node) : Prop :=
  ∃ out, n.head = .halt out ∧ Frame.rawFinished out = false

/-- The node's step is a call after which the caller fails to resume. -/
def EndsOnCall (n : Frame.Run.Node) : Bool :=
  match n.head with
  | .callDoneEnd .. | .callRanEnd .. => true
  | _ => false

/-- What holds of two consecutive points. -/
structure PairOK (pt pt' : Point) : Prop where
  kept : pt'.kept = true → pt'.restored = false → pt.kept = true
  frame : ∀ v', pt'.visit = some v' → v'.frameStart = false → pt'.frame = pt.frame ∧ pt'.path = pt.path
  stays : ∀ v, pt.visit = some v → StaysIn v.node = true → ∃ v', pt'.visit = some v' ∧ v'.frameStart = false
  halts : ∀ v, pt.visit = some v → HaltsUnfinished v.node → pt'.restored = true ∨ pt'.kept = false
  closes : pt.closes = true → pt.kept = true → ∃ v', pt'.visit = some v' ∧ v'.frameStart = false
  opens : (∀ v', pt'.visit = some v' → v'.frameStart = false) → ∀ x ∈ pt'.openFrames, x ∈ pt.openFrames
  entryOpens : ∀ v', pt'.visit = some v' → v'.frameStart = true → ∀ x ∈ pt.openFrames, x ∈ pt'.openFrames
  exitOpens : pt'.closes = true → pt'.kept = true → pt'.restored = false →
    (∃ v, pt.visit = some v ∧ spawnOf v = none) ∧ pt'.openFrames = pt.openFrames.tail
  cont : ∀ v', pt'.visit = some v' → v'.frameStart = false →
    (∃ v, pt.visit = some v ∧ v'.node.start.context = v.node.start.context ∧
      ((∃ pc s, v.node.head = .next pc s ∧ v'.node.start.state = s) ∨
        (∃ f res pc s, v.node.head = .callDone f res pc s ∧ v'.node.start.state = s))) ∨
    (pt.closes = true ∧ pt'.world = pt.world)
  pops : ∀ x, pt.kept = true → x ∈ pt.openFrames → x ∉ pt'.openFrames →
    ∃ v, pt.visit = some v ∧ pt'.openFrames = v.enclosing ∧ StaysIn v.node = false ∧ spawnOf v = none

/-- Every two consecutive points of a list are `PairOK`. -/
def Pairs : List Point → Prop
  | [] => True
  | [_] => True
  | pt :: pt' :: L => PairOK pt pt' ∧ Pairs (pt' :: L)

/-- No point of a list whose visit's step is a call after which the caller fails to resume is kept. -/
def EndsUnkept (L : List Point) : Prop :=
  ∀ pt ∈ L, ∀ v, pt.visit = some v → EndsOnCall v.node = true → pt.kept = false

theorem pairs_cons {pt : Point} {L : List Point} (h1 : ∀ pt', L.head? = some pt' → PairOK pt pt')
    (h2 : Pairs L) : Pairs (pt :: L) := by
  cases L with
  | nil => trivial
  | cons pt' L => exact ⟨h1 pt' rfl, h2⟩

theorem pairs_append : ∀ (A B : List Point), Pairs A → Pairs B →
    (∀ x y, A.getLast? = some x → B.head? = some y → PairOK x y) → Pairs (A ++ B)
  | [], _, _, hB, _ => hB
  | [a], _, _, hB, hj => pairs_cons (fun y hy => hj a y rfl hy) hB
  | a :: a' :: A, B, hA, hB, hj => ⟨hA.1, pairs_append (a' :: A) B hA.2 hB
      (fun x y hx hy => hj x y (by rw [List.getLast?_cons_cons]; exact hx) hy)⟩

/-- **Two consecutive points of a list whose pairs are all right.** -/
theorem pairs_get : ∀ (L : List Point), Pairs L → ∀ (j : Nat) (pt pt' : Point), L[j]? = some pt →
    L[j + 1]? = some pt' → PairOK pt pt'
  | [], _, _, _, _, h, _ => by cases h
  | [_], _, j, _, _, _, h' => by
    rw [List.getElem?_cons_succ, List.getElem?_nil] at h'; cases h'
  | a :: a' :: L, h, 0, pt, pt', h1, h2 => by
    rw [List.getElem?_cons_zero, Option.some.injEq] at h1
    rw [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h2
    subst h1; subst h2
    exact h.1
  | a :: a' :: L, h, j + 1, pt, pt', h1, h2 => by
    rw [List.getElem?_cons_succ] at h1 h2
    exact pairs_get (a' :: L) h.2 j pt pt' h1 h2

theorem endsUnkept_append {A B : List Point} (hA : EndsUnkept A) (hB : EndsUnkept B) : EndsUnkept (A ++ B) :=
  fun pt hpt => (List.mem_append.mp hpt).elim (hA pt) (hB pt)

theorem endsUnkept_cons {pt : Point} {L : List Point} (h1 : ∀ v, pt.visit = some v → EndsOnCall v.node = true →
    pt.kept = false) (h2 : EndsUnkept L) : EndsUnkept (pt :: L) := fun x hx =>
  (List.mem_cons.mp hx).elim (fun h => h ▸ h1) (h2 x)

/-! ## A frame's events: first and last -/

/-- **The first event of a frame's events** is the visit of its first node. -/
theorem eventsFrom_head {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat) :
    ∃ rest, Frame.Run.eventsFrom t path kept fs enc counter =
      .visit ⟨⟨r, out, t⟩, path, kept, fs, enc⟩ :: rest := by
  cases t <;> rw [Frame.Run.eventsFrom] <;> exact ⟨_, rfl⟩

/-- What the last event of a frame's events is: a visit whose step does not stay in the frame and,
if it halts, halts with the frame's exit; or the return boundary of a call after which the frame
failed to resume. -/
def LastShape (out : Except Fault Frame.Exit) : Frame.Run.Event → Prop
  | .visit v => StaysIn v.node = false ∧ (∀ o, v.node.head = .halt o → o = out) ∧
      (spawnOf v = none ∨ Frame.rawFinished out = false)
  | .exit w => (∃ f cr raw o, w.node.head = .callRanEnd f cr raw o) ∧ Frame.rawFinished out = false

theorem last_cons {α : Type} {x ev : α} {L : List α} (h : ∃ pre, L = pre ++ [ev]) :
    ∃ pre, x :: L = pre ++ [ev] := by
  obtain ⟨pre, h⟩ := h
  exact ⟨x :: pre, by rw [h, List.cons_append]⟩

theorem last_append {α : Type} {ev : α} (A : List α) {L : List α} (h : ∃ pre, L = pre ++ [ev]) :
    ∃ pre, A ++ L = pre ++ [ev] := by
  obtain ⟨pre, h⟩ := h
  exact ⟨A ++ pre, by rw [h, List.append_assoc]⟩

/-- **The last event of a frame's events** carries the frame's kept flag and has `LastShape`. -/
theorem eventsFrom_last : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (out : Except Fault Frame.Exit) (he : e = .exit out) (path : List Nat) (kept fs : Bool)
    (enc : List CallContext) (counter : Nat),
    ∃ ev, (∃ pre, Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter = pre ++ [ev]) ∧
      eventKept ev = kept ∧ LastShape out ev ∧
      ∀ b c o, (eventPoint b c o ev).1.openFrames = r.context :: enc := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he path kept fs enc counter
    cases he
    rw [Frame.Run.eventsFrom]
    exact ⟨_, ⟨[], rfl⟩, rfl, ⟨rfl, fun o h => by cases h; rfl, Or.inl rfl⟩, fun _ _ _ => rfl⟩
  | next hs rest ih =>
    intro out he path kept fs enc counter
    subst he
    rw [Frame.Run.eventsFrom]
    obtain ⟨ev, h1, h2, h3, h4⟩ := ih out rfl path kept false enc counter
    exact ⟨ev, last_cons h1, h2, h3, h4⟩
  | callDone hs he' hr rest ih =>
    intro out he path kept fs enc counter
    subst he
    rw [Frame.Run.eventsFrom]
    obtain ⟨ev, h1, h2, h3, h4⟩ := ih out rfl path kept false enc (counter + 1)
    exact ⟨ev, last_cons h1, h2, h3, h4⟩
  | callRan hs he' child hr rest ihc ih =>
    intro out he path kept fs enc counter
    subst he
    rw [Frame.Run.eventsFrom]
    obtain ⟨ev, h1, h2, h3, h4⟩ := ih out rfl path kept false enc (counter + 1)
    exact ⟨ev, last_cons (last_append _ (last_cons h1)), h2, h3, h4⟩
  | callDoneEnd hs he' hr =>
    intro out he path kept fs enc counter
    cases he
    rw [Frame.Run.eventsFrom]
    exact ⟨_, ⟨[], rfl⟩, rfl, ⟨rfl, fun o h => (by cases h), Or.inr (resumeCaller_error_raw hr)⟩,
      fun _ _ _ => rfl⟩
  | callRanEnd hs he' child hr ihc =>
    intro out he path kept fs enc counter
    cases he
    rw [Frame.Run.eventsFrom]
    exact ⟨_, last_cons ⟨_, rfl⟩, rfl, ⟨⟨_, _, _, _, rfl⟩, resumeCaller_error_raw hr⟩,
      fun b c o => by simp only [eventPoint]; split <;> rfl⟩

/-! ## Event points -/

theorem eventPoints_head? (b : Nat) (c : Bool) (o : List (List Address)) (ev : Frame.Run.Event)
    (E : List Frame.Run.Event) : (eventPoints b c o (ev :: E)).head? = some (eventPoint b c o ev).1 := rfl

theorem eventPoints_getLast? (b : Nat) (c : Bool) (o : List (List Address)) {E : List Frame.Run.Event}
    {ev : Frame.Run.Event} (h : ∃ pre, E = pre ++ [ev]) :
    ∃ o', (eventPoints b c o E).getLast? = some (eventPoint b c o' ev).1 := by
  obtain ⟨pre, rfl⟩ := h
  rw [eventPoints_append]
  exact ⟨outerAfter b c o pre, List.getLast?_concat⟩

theorem eventPoint_exit_ranEnd (b : Nat) (c : Bool) (o : List (List Address)) (w : Frame.Run.Visit)
    {f : Frame} {cr : Frame.Running} {raw o' : Except Fault Frame.Exit}
    (h : w.node.head = .callRanEnd f cr raw o') :
    (eventPoint b c o (.exit w)).1.visit = none ∧
      (eventPoint b c o (.exit w)).1.restored = !Frame.settlementCommits f raw ∧
      (eventPoint b c o (.exit w)).1.kept = (w.kept && c) := by
  simp only [eventPoint, h, and_self]

/-- The last event's point is kept exactly when the event and its root are. -/
theorem lastPoint_kept (b : Nat) (c : Bool) (o : List (List Address)) {out : Except Fault Frame.Exit}
    {ev : Frame.Run.Event} (h : LastShape out ev) : (eventPoint b c o ev).1.kept = (eventKept ev && c) := by
  cases ev with
  | visit v => rfl
  | exit w =>
    obtain ⟨⟨f, cr, raw, o', hh⟩, -⟩ := h
    exact (eventPoint_exit_ranEnd b c o w hh).2.2

/-- **From the last event's point to the point after it** (a return boundary, or a root's raw
outcome), described by its fields. -/
theorem pair_last {b : Nat} {c : Bool} {o : List (List Address)} {out : Except Fault Frame.Exit}
    {ev : Frame.Run.Event} (hL : LastShape out ev) {X : Point} (hX : X.visit = none)
    (hK : X.kept = true → X.restored = false → (eventKept ev && c) = true)
    (hR : Frame.rawFinished out = false → X.restored = true ∨ X.kept = false)
    (hfin : (eventKept ev && c) = true → Frame.rawFinished out = true)
    (hO : ∀ x ∈ X.openFrames, x ∈ (eventPoint b c o ev).1.openFrames)
    (hE : X.closes = true → X.kept = true → X.restored = false →
      (∃ v, ev = .visit v ∧ spawnOf v = none) ∧ X.openFrames = (eventPoint b c o ev).1.openFrames.tail)
    (hTail : X.openFrames = (eventPoint b c o ev).1.openFrames.tail) :
    PairOK (eventPoint b c o ev).1 X where
  kept := fun h1 h2 => by rw [lastPoint_kept b c o hL]; exact hK h1 h2
  frame := fun v' h => (by rw [hX] at h; cases h)
  stays := fun v hv hs => by
    obtain ⟨rfl, -⟩ := eventPoint_visit b c o ev v hv
    rw [hL.1] at hs
    cases hs
  halts := fun v hv hh => by
    obtain ⟨rfl, -⟩ := eventPoint_visit b c o ev v hv
    obtain ⟨o', ho, hf⟩ := hh
    rw [hL.2.1 o' ho] at hf
    exact hR hf
  closes := fun hc hk => by
    cases ev with
    | visit v => cases hc
    | exit w =>
      rw [lastPoint_kept b c o hL] at hk
      have := hfin hk
      rw [hL.2] at this
      cases this
  opens := fun _ => hO
  entryOpens := fun v' h => (by rw [hX] at h; cases h)
  exitOpens := fun h1 h2 h3 => by
    obtain ⟨⟨v, rfl, hv⟩, ho⟩ := hE h1 h2 h3
    exact ⟨⟨v, rfl, hv⟩, ho⟩
  cont := fun v' h => (by rw [hX] at h; cases h)
  pops := fun _ hk _ _ => by
    rw [lastPoint_kept b c o hL] at hk
    have hf := hfin hk
    cases ev with
    | visit v =>
      have noSpawn := hL.2.2.resolve_right (fun h => by rw [hf] at h; cases h)
      exact ⟨v, rfl, hTail, hL.1, noSpawn⟩
    | exit w => rw [hL.2] at hf; cases hf

/-- From a visit to the visit of its frame's next node. -/
theorem pair_next {b : Nat} {c : Bool} {o o' : List (List Address)} {v v' : Frame.Run.Visit}
    (hk : v'.kept = v.kept) (hfs : v'.frameStart = false)
    (hctx : v'.node.start.context = v.node.start.context) (hp : v'.path = v.path)
    (henc : v'.enclosing = v.enclosing) (hh : ¬ HaltsUnfinished v.node)
    (hcont : (∃ pc s, v.node.head = .next pc s ∧ v'.node.start.state = s) ∨
      (∃ f res pc s, v.node.head = .callDone f res pc s ∧ v'.node.start.state = s)) :
    PairOK (eventPoint b c o (.visit v)).1 (eventPoint b c o' (.visit v')).1 where
  kept := fun h _ => by
    show (v.kept && c) = true
    have h' : (v'.kept && c) = true := h
    rw [hk] at h'
    exact h'
  frame := fun _ _ _ => ⟨by show some _ = some _; rw [hctx], by show some _ = some _; rw [hp]⟩
  stays := fun _ _ _ => ⟨v', rfl, hfs⟩
  halts := fun _ h hu => by
    cases h
    exact absurd hu hh
  closes := fun h => (nomatch h)
  opens := fun _ x hx => by
    show x ∈ v.node.start.context :: v.enclosing
    have hx' : x ∈ v'.node.start.context :: v'.enclosing := hx
    rw [hctx, henc] at hx'
    exact hx'
  entryOpens := fun _ h hf => by cases h; rw [hfs] at hf; cases hf
  exitOpens := fun h => (nomatch h)
  cont := fun _ h _ => by cases h; exact .inl ⟨v, rfl, hctx, hcont⟩
  pops := fun x _ hx hn => by
    exfalso
    apply hn
    change x ∈ v'.node.start.context :: v'.enclosing
    rw [hctx, henc]
    exact hx

/-- From a call site's visit to its child's first visit. -/
theorem pair_child {b : Nat} {c : Bool} {o o' : List (List Address)} {v w : Frame.Run.Visit}
    (hfs : w.frameStart = true) (hk : w.kept = true → v.kept = true) (hs : StaysIn v.node = false)
    (hh : ¬ HaltsUnfinished v.node) (henc : w.enclosing = v.node.start.context :: v.enclosing) :
    PairOK (eventPoint b c o (.visit v)).1 (eventPoint b c o' (.visit w)).1 where
  kept := fun h _ => by
    show (v.kept && c) = true
    have h' : (w.kept && c) = true := h
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp h'
    rw [hk h1, h2]
    rfl
  frame := fun v' h hf => by
    cases h
    rw [hfs] at hf
    cases hf
  stays := fun _ h hst => by
    cases h
    rw [hs] at hst
    cases hst
  halts := fun _ h hu => by
    cases h
    exact absurd hu hh
  closes := fun h => (nomatch h)
  opens := fun h => by have := h w rfl; rw [hfs] at this; cases this
  entryOpens := fun _ _ _ x hx => by
    show x ∈ w.node.start.context :: w.enclosing
    rw [henc]
    exact List.mem_cons_of_mem _ hx
  exitOpens := fun h => (nomatch h)
  cont := fun _ h hf => by cases h; rw [hfs] at hf; cases hf
  pops := fun x _ hx hn => by
    exfalso
    apply hn
    change x ∈ w.node.start.context :: w.enclosing
    rw [henc]
    exact List.mem_cons_of_mem _ hx

/-- From a return boundary to the visit of the caller's next node. -/
theorem pair_resume {b : Nat} {c : Bool} {o o' : List (List Address)} {w v' : Frame.Run.Visit}
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (hw : w.node.head = .callRan f cr raw pc s) (hk : v'.kept = w.kept) (hfs : v'.frameStart = false)
    (hctx : v'.node.start.context = w.node.start.context) (hp : v'.path = w.path)
    (henc : v'.enclosing = w.enclosing) (hst : v'.node.start.state = s) :
    PairOK (eventPoint b c o (.exit w)).1 (eventPoint b c o' (.visit v')).1 := by
  obtain ⟨hwo, hcl, hv, -, hf, hpa, hke, -⟩ := eventPoint_exit_ran b c o w hw
  have hop : (eventPoint b c o (.exit w)).1.openFrames = w.node.start.context :: w.enclosing := by
    simp only [eventPoint, hw]
  refine ⟨fun h _ => ?_, fun _ _ _ => ⟨?_, ?_⟩, fun _ h => (by rw [hv] at h; cases h),
    fun _ h => (by rw [hv] at h; cases h), fun _ _ => ⟨v', rfl, hfs⟩, fun _ x hx => ?_,
    fun _ h hf => (by cases h; rw [hfs] at hf; cases hf), fun h => (nomatch h),
    fun _ _ _ => .inr ⟨hcl, by show v'.node.start.state.world = _; rw [hwo, hst]⟩, fun x _ hx hn => ?_⟩
  · rw [hke]
    have h' : (v'.kept && c) = true := h
    rw [hk] at h'
    exact h'
  · rw [hf]; show some _ = some _; rw [hctx]
  · rw [hpa]; show some _ = some _; rw [hp]
  · rw [hop, ← hctx, ← henc]
    exact hx
  · exfalso
    apply hn
    change x ∈ v'.node.start.context :: v'.enclosing
    rw [hctx, henc, ← hop]
    exact hx

theorem not_halts_of_stays {n : Frame.Run.Node} (h : StaysIn n = true) : ¬ HaltsUnfinished n := by
  rintro ⟨o, ho, -⟩
  unfold StaysIn at h
  rw [ho] at h
  cases h

/-! ## A frame's event points -/

/-- **The pairs of a frame's event points**, and no point ending on a failed resumption kept, for a
frame whose exit finishes whenever it and its root are kept. -/
theorem ev_pairs : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e)
    (out : Except Fault Frame.Exit) (he : e = .exit out) (b : Nat) (c : Bool) (path : List Nat)
    (kept fs : Bool) (enc : List CallContext) (counter : Nat) (o : List (List Address)),
    ((kept && c) = true → Frame.rawFinished out = true) →
    Pairs (eventPoints b c o (Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter)) ∧
      EndsUnkept (eventPoints b c o (Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter)) := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | halt hs =>
    intro out he b c path kept fs enc counter o _
    cases he
    rw [Frame.Run.eventsFrom]
    refine ⟨trivial, endsUnkept_cons (fun v hv h => ?_) (fun _ h => (nomatch h))⟩
    cases hv
    cases h
  | @next r0 pc0 st0 e0 hs rest ih =>
    intro out he b c path kept fs enc counter o hk
    subst he
    rw [Frame.Run.eventsFrom]
    obtain ⟨h1, h2⟩ := ih out rfl b c path kept false enc counter _ hk
    obtain ⟨R, hR⟩ := eventsFrom_head rest path kept false enc counter
    rw [hR] at h1 h2
    rw [eventPoints, hR]
    refine ⟨pairs_cons (fun y hy => ?_) h1, endsUnkept_cons (fun v hv h => ?_) h2⟩
    · rw [eventPoints_head?, Option.some.injEq] at hy
      subst hy
      exact pair_next rfl rfl rfl rfl rfl (not_halts_of_stays rfl) (.inl ⟨_, _, rfl, rfl⟩)
    · cases hv; cases h
  | @callDone r0 ch0 pd0 pc0 res0 st0 e0 hs he' hr rest ih =>
    intro out he b c path kept fs enc counter o hk
    subst he
    rw [Frame.Run.eventsFrom]
    obtain ⟨h1, h2⟩ := ih out rfl b c path kept false enc (counter + 1) _ hk
    obtain ⟨R, hR⟩ := eventsFrom_head rest path kept false enc (counter + 1)
    rw [hR] at h1 h2
    rw [eventPoints, hR]
    refine ⟨pairs_cons (fun y hy => ?_) h1, endsUnkept_cons (fun v hv h => ?_) h2⟩
    · rw [eventPoints_head?, Option.some.injEq] at hy
      subst hy
      exact pair_next rfl rfl rfl rfl rfl (not_halts_of_stays rfl) (.inr ⟨_, _, _, _, rfl, rfl⟩)
    · cases hv; cases h
  | @callRan r0 f pend pc cr raw st out' hs he' child hr rest ihc ih =>
    intro out he b c path kept fs enc counter o hk
    subst he
    rw [Frame.Run.eventsFrom]
    have hkc : ((kept && Frame.settlementCommits f raw) && c) = true → Frame.rawFinished raw = true := by
      intro h2
      rw [Bool.and_assoc, Bool.and_comm (Frame.settlementCommits f raw), ← Bool.and_assoc] at h2
      exact Frame.raw_commits_of_settlementCommits (Bool.and_eq_true_iff.mp h2).2
    obtain ⟨C, hC⟩ := eventsFrom_head child (path ++ [counter]) (kept && Frame.settlementCommits f raw) true
      (r0.context :: enc) 0
    obtain ⟨evC, hlC, hkC, hsC, hoC⟩ := eventsFrom_last child raw rfl (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0
    obtain ⟨R, hR⟩ := eventsFrom_head rest path kept false enc (counter + 1)
    rw [eventPoints, eventPoints_append, eventPoints]
    obtain ⟨oL, hoL⟩ := eventPoints_getLast? b c (eventPoint b c o (.visit ⟨⟨r0, out, .callRan hs he' child hr rest⟩,
      path, kept, fs, enc⟩)).2 hlC
    obtain ⟨c1, c2⟩ := ihc raw rfl b c (path ++ [counter]) (kept && Frame.settlementCommits f raw) true
      (r0.context :: enc) 0 (eventPoint b c o (.visit ⟨⟨r0, out, .callRan hs he' child hr rest⟩,
      path, kept, fs, enc⟩)).2 hkc
    obtain ⟨r1, r2⟩ := ih out rfl b c path kept false enc (counter + 1) _ hk
    rw [hR] at r1 r2
    rw [hR]
    have hexit := eventPoint_exit_ran b c (outerAfter b c (eventPoint b c o (.visit ⟨⟨r0, out, .callRan hs he' child hr
      rest⟩, path, kept, fs, enc⟩)).2 (Frame.Run.eventsFrom child (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0))
      (w := ⟨⟨r0, out, .callRan hs he' child hr rest⟩, path, kept, fs, enc⟩) rfl
    obtain ⟨-, -, hxv, hxr, -, -, hxk, -⟩ := hexit
    refine ⟨pairs_cons (fun y hy => ?_) (pairs_append _ _ c1 (pairs_cons (fun y hy => ?_) r1)
      (fun x y hx hy => ?_)), endsUnkept_cons (fun v hv h => by cases hv; cases h)
      (endsUnkept_append c2 (endsUnkept_cons (fun v hv => (by rw [hxv] at hv; cases hv)) r2))⟩
    · rw [hC] at hy
      rw [List.head?_append, eventPoints_head?, Option.some_or, Option.some.injEq] at hy
      subst hy
      exact pair_child rfl (fun h => (Bool.and_eq_true_iff.mp h).1) rfl (fun ⟨_, h, _⟩ => (nomatch h)) rfl
    · rw [eventPoints_head?, Option.some.injEq] at hy
      subst hy
      exact pair_resume rfl rfl rfl rfl rfl rfl rfl
    · rw [hoL, Option.some.injEq] at hx
      rw [List.head?_cons, Option.some.injEq] at hy
      subst hx; subst hy
      refine pair_last hsC hxv (fun h1 h2 => ?_) (fun hf => Or.inl ?_) (fun h => hkc (by rw [← hkC]; exact h))
        (fun x hx => by rw [hoC]; exact List.mem_cons_of_mem _ hx) (fun _ _ h3 => ?_) (by rw [hoC]; rfl)
      · rw [hxr] at h2
        rw [hxk] at h1
        have hcm : Frame.settlementCommits f raw = true := by
          cases hcm : Frame.settlementCommits f raw
          · rw [hcm] at h2; cases h2
          · rfl
        rw [hkC, hcm, Bool.and_true]
        exact h1
      · rw [hxr]
        cases hcm : Frame.settlementCommits f raw
        · rfl
        · rw [Frame.raw_commits_of_settlementCommits hcm] at hf; cases hf
      · have hcm : Frame.settlementCommits f raw = true := by
          rw [hxr] at h3
          cases hcm : Frame.settlementCommits f raw
          · rw [hcm] at h3; cases h3
          · rfl
        have hfr := Frame.raw_commits_of_settlementCommits hcm
        cases evC with
        | visit v =>
          refine ⟨⟨v, rfl, ?_⟩, by rw [hoC]; rfl⟩
          rcases hsC.2.2 with h | h
          · exact h
          · rw [hfr] at h; cases h
        | exit w => rw [hsC.2] at hfr; cases hfr
  | @callDoneEnd r0 ch0 pd0 pc0 res0 o0 hs he' hr =>
    intro out he b c path kept fs enc counter o hk
    cases he
    rw [Frame.Run.eventsFrom]
    refine ⟨trivial, endsUnkept_cons (fun v hv _ => ?_) (fun _ h => (nomatch h))⟩
    cases hv
    show (kept && c) = false
    cases hkc : (kept && c)
    · rfl
    · have := hk hkc
      rw [resumeCaller_error_raw hr] at this
      cases this
  | @callRanEnd r0 f pend pc cr raw o0 hs he' child hr ihc =>
    intro out he b c path kept fs enc counter o hk
    cases he
    rw [Frame.Run.eventsFrom]
    have hk0 : (kept && c) = false := by
      cases hkc : (kept && c)
      · rfl
      · have := hk hkc
        rw [resumeCaller_error_raw hr] at this
        cases this
    obtain ⟨C, hC⟩ := eventsFrom_head child (path ++ [counter]) false true (r0.context :: enc) 0
    obtain ⟨evC, hlC, hkC, hsC, hoC⟩ := eventsFrom_last child raw rfl (path ++ [counter]) false true
      (r0.context :: enc) 0
    rw [eventPoints, eventPoints_append, eventPoints]
    obtain ⟨oL, hoL⟩ := eventPoints_getLast? b c (eventPoint b c o (.visit ⟨⟨r0, o0, .callRanEnd hs he' child hr⟩,
      path, kept, fs, enc⟩)).2 hlC
    obtain ⟨c1, c2⟩ := ihc raw rfl b c (path ++ [counter]) false true (r0.context :: enc) 0
      (eventPoint b c o (.visit ⟨⟨r0, o0, .callRanEnd hs he' child hr⟩, path, kept, fs, enc⟩)).2
      (fun h => (by rw [Bool.false_and] at h; cases h))
    have hexit := eventPoint_exit_ranEnd b c (outerAfter b c (eventPoint b c o (.visit ⟨⟨r0, o0, .callRanEnd hs he'
      child hr⟩, path, kept, fs, enc⟩)).2 (Frame.Run.eventsFrom child (path ++ [counter]) false true
      (r0.context :: enc) 0))
      (w := ⟨⟨r0, o0, .callRanEnd hs he' child hr⟩, path, kept, fs, enc⟩) rfl
    obtain ⟨hxv, hxr, hxk⟩ := hexit
    refine ⟨pairs_cons (fun y hy => ?_) (pairs_append _ _ c1 trivial (fun x y hx hy => ?_)),
      endsUnkept_cons (fun v hv _ => ?_) (endsUnkept_append c2
        (endsUnkept_cons (fun v hv => (by rw [hxv] at hv; cases hv)) (fun _ h => (nomatch h))))⟩
    · rw [hC] at hy
      rw [List.head?_append, eventPoints_head?, Option.some_or, Option.some.injEq] at hy
      subst hy
      exact pair_child rfl (fun h => by cases h) rfl (fun ⟨_, h, _⟩ => (nomatch h)) rfl
    · rw [hoL, Option.some.injEq] at hx
      rw [eventPoints, List.head?_cons, Option.some.injEq] at hy
      subst hx; subst hy
      refine pair_last hsC hxv (fun h1 _ => ?_) (fun hf => Or.inl ?_)
        (fun h => by rw [hkC, Bool.false_and] at h; cases h)
        (fun x hx => by rw [hoC]; exact List.mem_cons_of_mem _ hx)
        (fun _ h2 _ => by rw [hxk] at h2; have : (kept && c) = true := h2; rw [hk0] at this; cases this)
        (by rw [hoC]; rfl)
      · rw [hxk] at h1
        show _ = true
        have : (kept && c) = true := h1
        rw [hk0] at this
        cases this
      · rw [hxr]
        cases hcm : Frame.settlementCommits f raw
        · rfl
        · rw [Frame.raw_commits_of_settlementCommits hcm] at hf; cases hf
    · cases hv
      exact hk0

/-! ## Single points -/

/-- What holds of every single point: a tip is kept; a visit's point is kept when its visit and its
root are; a point reached by an undoing is a return boundary or lies outside every frame; a point in
a frame that is no return boundary is a visit. -/
structure PointShape (pt : Point) : Prop where
  tipKept : pt.tip = true → pt.kept = true
  visitKept : ∀ v, pt.visit = some v → pt.kept = (v.kept && pt.rootCommits)
  restoredAt : pt.restored = true → pt.closes = true ∨ pt.frame = none
  frameVisit : ∀ ctx, pt.frame = some ctx → pt.closes = false → ∃ v, pt.visit = some v
  visitFrame : ∀ v, pt.visit = some v → pt.frame = some v.node.start.context
  closesFrame : pt.closes = true → pt.frame = pt.openFrames.head?
  visitCloses : ∀ v, pt.visit = some v → pt.closes = false
  markerFrames : pt.visit = none → pt.closes = false → pt.openFrames = []

theorem pointShape_event (b : Nat) (c : Bool) (o : List (List Address)) (ev : Frame.Run.Event) :
    PointShape (eventPoint b c o ev).1 := by
  cases ev with
  | visit v => exact ⟨fun h => (nomatch h), fun _ h => by cases h; rfl, fun h => (nomatch h),
      fun _ _ _ => ⟨v, rfl⟩, fun _ h => by cases h; rfl, fun h => (nomatch h), fun _ _ => rfl, fun hv => (nomatch hv)⟩
  | exit w =>
    unfold eventPoint
    dsimp only
    split
    · exact ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun _ => Or.inl rfl, fun _ _ h => (nomatch h),
      fun _ h => (nomatch h), fun _ => rfl, fun _ h => (nomatch h), fun _ hc => (nomatch hc)⟩
    · exact ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun _ => Or.inl rfl, fun _ _ h => (nomatch h),
      fun _ h => (nomatch h), fun _ => rfl, fun _ h => (nomatch h), fun _ hc => (nomatch hc)⟩
    · exact ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun _ => Or.inl rfl, fun _ _ h => (nomatch h),
      fun _ h => (nomatch h), fun _ => rfl, fun _ h => (nomatch h), fun _ hc => (nomatch hc)⟩

theorem mem_eventPoints {b : Nat} {c : Bool} : ∀ {o : List (List Address)} {E : List Frame.Run.Event}
    {pt : Point}, pt ∈ eventPoints b c o E → ∃ o' ev, pt = (eventPoint b c o' ev).1
  | _, [], _, h => by cases h
  | o, ev :: E, pt, h => by
    rw [eventPoints] at h
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨o, ev, rfl⟩
    · exact mem_eventPoints h

/-! ## Segments of a history's points -/

/-- A list of points whose pairs are right, whose first point is no frame continuation, and whose
last point is kept and no visit. -/
structure SegOK (L : List Point) : Prop where
  pairs : Pairs L
  ends : EndsUnkept L
  first : ∀ pt, L.head? = some pt → (∀ v, pt.visit = some v → v.frameStart = true) ∧
    (pt.visit = none → pt.openFrames = [] ∧ pt.closes = false)
  last : ∀ pt, L.getLast? = some pt → pt.kept = true ∧ pt.visit = none ∧ pt.closes = false ∧ pt.openFrames = []
  shape : ∀ pt ∈ L, PointShape pt

theorem segOK_nil : SegOK [] :=
  ⟨trivial, fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h)⟩

theorem segOK_append {A B : List Point} (hA : SegOK A) (hB : SegOK B) : SegOK (A ++ B) where
  pairs := pairs_append A B hA.pairs hB.pairs fun x y hx hy => by
    obtain ⟨hxk, hxv, hxc, hxo⟩ := hA.last x hx
    obtain ⟨hyf, hyo⟩ := hB.first y hy
    refine ⟨fun _ _ => hxk, fun v' hv' hf => (by rw [hyf v' hv'] at hf; cases hf),
      fun v hv => (by rw [hxv] at hv; cases hv), fun v hv => (by rw [hxv] at hv; cases hv),
      fun hc => (by rw [hxc] at hc; cases hc), fun hn x hx' => ?_, fun _ _ _ x hx' => ?_, fun hc _ _ => ?_,
      fun v' hv' hf => (by rw [hyf v' hv'] at hf; cases hf), fun _ _ hx' _ => (by rw [hxo] at hx'; cases hx')⟩
    · cases hyv : y.visit with
      | none => rw [(hyo hyv).1] at hx'; cases hx'
      | some v' => have := hn v' hyv; rw [hyf v' hyv] at this; cases this
    · rw [hxo] at hx'; cases hx'
    · cases hyv : y.visit with
      | none => rw [(hyo hyv).2] at hc; cases hc
      | some v' =>
        rw [(hB.shape y (List.mem_of_getElem? (by rw [← List.head?_eq_getElem?]; exact hy))).visitCloses v' hyv]
          at hc
        cases hc
  ends := endsUnkept_append hA.ends hB.ends
  first := fun pt h => by
    cases A with
    | nil => exact hB.first pt h
    | cons a A => exact hA.first pt h
  last := fun pt h => by
    rw [List.getLast?_append] at h
    cases hb : B.getLast? with
    | none => rw [hb, Option.none_or] at h; exact hA.last pt h
    | some y => rw [hb, Option.some_or] at h; cases h; exact hB.last _ hb
  shape := fun pt h => (List.mem_append.mp h).elim (hA.shape pt) (hB.shape pt)

/-- A point outside every frame run, kept. -/
def Plain (pt : Point) : Prop :=
  pt.visit = none ∧ pt.kept = true ∧ pt.frame = none ∧ pt.closes = false ∧ pt.openFrames = []

/-- A list of kept points, none of them a visit. -/
theorem segOK_plain {L : List Point} (h : ∀ pt ∈ L, Plain pt) : SegOK L where
  pairs := by
    induction L with
    | nil => trivial
    | cons pt L ih =>
      refine pairs_cons (fun y hy => ?_) (ih fun q hq => h q (List.mem_cons_of_mem _ hq))
      obtain ⟨p1, p2, -, p4, p5⟩ := h pt List.mem_cons_self
      obtain ⟨y1, -, -, y4, y5⟩ :=
        h y (List.mem_cons_of_mem _ (List.mem_of_getElem? (by rw [← List.head?_eq_getElem?]; exact hy)))
      exact ⟨fun _ _ => p2, fun v hv => (by rw [y1] at hv; cases hv),
        fun v hv => (by rw [p1] at hv; cases hv), fun v hv => (by rw [p1] at hv; cases hv),
        fun hc => (by rw [p4] at hc; cases hc), fun _ x hx => (by rw [y5] at hx; cases hx),
        fun v hv => (by rw [y1] at hv; cases hv), fun hc => (by rw [y4] at hc; cases hc),
        fun v hv => (by rw [y1] at hv; cases hv), fun _ _ hx _ => (by rw [p5] at hx; cases hx)⟩
  ends := fun pt hpt v hv => (by rw [(h pt hpt).1] at hv; cases hv)
  first := fun pt hpt => by
    have := h pt (List.mem_of_getElem? (by rw [← List.head?_eq_getElem?]; exact hpt))
    exact ⟨fun v hv => (by rw [this.1] at hv; cases hv), fun _ => ⟨this.2.2.2.2, this.2.2.2.1⟩⟩
  last := fun pt hpt => by
    have := h pt (List.mem_of_getLast? hpt)
    exact ⟨this.2.1, this.1, this.2.2.2.1, this.2.2.2.2⟩
  shape := fun pt hpt => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h pt hpt
    exact ⟨fun _ => h2, fun v hv => (by rw [h1] at hv; cases hv), fun _ => Or.inr h3,
      fun ctx hc => (by rw [h3] at hc; cases hc), fun v hv => (by rw [h1] at hv; cases hv),
      fun hc => (by rw [h4] at hc; cases hc), fun v hv => (by rw [h1] at hv; cases hv), fun _ _ => h5⟩

theorem segOK_single {pt : Point} (h : Plain pt) : SegOK [pt] :=
  segOK_plain fun q hq => by rw [List.mem_singleton.mp hq]; exact h

/-- **A root's points.** -/
theorem segOK_root (b : Nat) (root : TopLevel.Execution) : SegOK (rootPoints b root) := by
  unfold rootPoints
  dsimp only
  have hk : ((true && Frame.settlementCommits root.frame root.outcome) = true →
      Frame.rawFinished root.outcome = true) := fun h =>
    Frame.raw_commits_of_settlementCommits (by rw [Bool.true_and] at h; exact h)
  obtain ⟨h1, h2⟩ := ev_pairs root.run root.outcome rfl b (Frame.settlementCommits root.frame root.outcome) [] true
    true [] 0 [] hk
  obtain ⟨E, hE⟩ := eventsFrom_head root.run [] true true [] 0
  obtain ⟨ev, hl, hke, hs, hframes⟩ := eventsFrom_last root.run root.outcome rfl [] true true [] 0
  obtain ⟨oL, hoL⟩ := eventPoints_getLast? b (Frame.settlementCommits root.frame root.outcome) [] hl
  unfold Frame.Run.events
  refine ⟨pairs_append _ _ h1 ⟨⟨fun h1 h2 => ?_, fun v h => (nomatch h), fun v h => (nomatch h),
    fun v h => (nomatch h), fun h => (nomatch h), fun _ _ h => (nomatch h), fun _ h => (nomatch h),
    fun h => (nomatch h), fun _ h => (nomatch h), fun _ _ h => (nomatch h)⟩,
    trivial⟩ (fun x y hx hy => ?_),
    endsUnkept_append h2 (fun pt hpt v hv => by
      rcases List.mem_cons.mp hpt with rfl | hpt
      · cases hv
      · rw [List.mem_singleton.mp hpt] at hv; cases hv), fun pt hpt => ?_, fun pt hpt => ?_,
    fun pt hpt => ?_⟩
  · -- raw outcome to settled world
    show Frame.settlementCommits root.frame root.outcome = true
    cases hcm : Frame.settlementCommits root.frame root.outcome
    · have : (!Frame.settlementCommits root.frame root.outcome) = false := h2
      rw [hcm] at this; cases this
    · rfl
  · rw [hoL, Option.some.injEq] at hx
    rw [List.head?_cons, Option.some.injEq] at hy
    subst hx; subst hy
    refine pair_last hs rfl (fun h1 _ => ?_) (fun hf => Or.inr ?_) (fun h => hk (by rw [hke] at h; exact h))
      (fun _ h => (nomatch h)) (fun h => (nomatch h)) (by rw [hframes]; rfl)
    · rw [hke]; exact h1
    · show Frame.settlementCommits root.frame root.outcome = false
      cases hcm : Frame.settlementCommits root.frame root.outcome
      · rfl
      · rw [Frame.raw_commits_of_settlementCommits hcm] at hf; cases hf
  · rw [hE, List.head?_append, eventPoints_head?, Option.some_or, Option.some.injEq] at hpt
    subst hpt
    exact ⟨fun v hv => by cases hv; rfl, fun h => (nomatch h)⟩
  · rw [List.getLast?_append, List.getLast?_cons_cons, List.getLast?_singleton, Option.some_or,
      Option.some.injEq] at hpt
    subst hpt
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rcases List.mem_append.mp hpt with hpt | hpt
    · obtain ⟨o', ev', rfl⟩ := mem_eventPoints hpt
      exact pointShape_event _ _ _ _
    · rcases List.mem_cons.mp hpt with rfl | hpt
      · exact ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun h => (nomatch h), fun _ h => (nomatch h),
          fun _ h => (nomatch h), fun h => (nomatch h), fun _ h => (nomatch h), fun _ _ => rfl⟩
      · rw [List.mem_singleton.mp hpt]
        exact ⟨fun h => (nomatch h), fun _ h => (nomatch h), fun _ => Or.inr rfl, fun _ h => (nomatch h),
          fun _ h => (nomatch h), fun h => (nomatch h), fun _ h => (nomatch h), fun _ _ => rfl⟩

theorem segOK_top (b : Nat) (run : TopLevel.Result) : SegOK (topPoints b run) := by
  cases run with
  | refused _ => exact segOK_nil
  | frame f _ top =>
    unfold topPoints
    refine segOK_append (A := [_]) (segOK_single ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_
    cases f.topLevelExecution? with
    | some r => exact segOK_root b _
    | none => exact segOK_single ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem segOK_tx (b : Nat) (run : Transaction.Result) : SegOK (txPoints b run) := by
  unfold txPoints
  dsimp only
  refine segOK_append (A := [_]) (segOK_single ⟨rfl, rfl, rfl, rfl, rfl⟩) (segOK_append (A := [_]) (segOK_single ⟨rfl, rfl, rfl, rfl, rfl⟩) ?_)
  refine segOK_append (segOK_append (segOK_append (segOK_top b _) (segOK_plain ?_)) (segOK_plain ?_))
    (segOK_plain ?_)
  · intro pt hpt
    rcases List.mem_cons.mp hpt with rfl | hpt
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · rw [List.mem_singleton] at hpt
      rw [hpt]
      exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro pt hpt
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · intro pt hpt
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem segOK_op (b : Nat) (σ : State) (op : Body.OperationResult) : SegOK (opPoints b σ op) := by
  cases op with
  | systemCall _ _ sr => exact segOK_append (A := [_]) (segOK_single ⟨rfl, rfl, rfl, rfl, rfl⟩) (segOK_top b _)
  | requestCall _ _ _ sr => exact segOK_append (A := [_]) (segOK_single ⟨rfl, rfl, rfl, rfl, rfl⟩) (segOK_top b _)
  | transaction run => exact segOK_tx b run
  | withdrawals _ ws =>
    refine segOK_plain fun pt hpt => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | rewards _ _ _ => exact segOK_single ⟨rfl, rfl, rfl, rfl, rfl⟩
  | depositRequests _ => exact segOK_nil
  | buildAccessList _ => exact segOK_nil
  | checkAccessListLimit => exact segOK_nil

theorem segOK_ops (b : Nat) : ∀ (σ : State) (ops : List Body.OperationResult), SegOK (opsPoints b σ ops)
  | _, [] => segOK_nil
  | σ, op :: ops => segOK_append (segOK_op b σ op) (segOK_ops b _ ops)

theorem segOK_flatMap {α : Type} (f : α → List Point) : ∀ (L : List α), (∀ x ∈ L, SegOK (f x)) →
    SegOK (L.flatMap f)
  | [], _ => segOK_nil
  | x :: L, h => by
    rw [List.flatMap_cons]
    exact segOK_append (h x List.mem_cons_self) (segOK_flatMap f L fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **The history's points.** -/
theorem segOK_history (hist : History) : SegOK hist.points := by
  unfold History.points
  refine segOK_append (A := [_]) (segOK_single ⟨rfl, rfl, rfl, rfl, rfl⟩) (segOK_flatMap _ _ fun x _ => ?_)
  exact segOK_append (segOK_ops _ _ _) (segOK_single ⟨rfl, rfl, rfl, rfl, rfl⟩)

/-- **Two consecutive places of a history.** -/
theorem point_pairs (hist : History) (j : hist.Place) (k : hist.Place) (hk : k.val = j.val + 1) :
    PairOK (hist.pt j) (hist.pt k) :=
  pairs_get hist.points (segOK_history hist).pairs j.val _ _ (List.getElem?_eq_getElem j.isLt)
    (by rw [← hk]; exact List.getElem?_eq_getElem k.isLt)

/-- **No kept point is a call after which its caller fails to resume.** -/
theorem kept_not_endsOnCall (hist : History) (j : hist.Place) {v : Frame.Run.Visit}
    (hv : (hist.pt j).visit = some v) (hk : (hist.pt j).kept = true) : EndsOnCall v.node = false := by
  cases h : EndsOnCall v.node
  · rfl
  · have := (segOK_history hist).ends (hist.pt j) (List.getElem_mem j.isLt) v hv h
    rw [hk] at this
    cases this

/-- **Every single point of a history** has `PointShape`. -/
theorem point_shape (hist : History) (j : hist.Place) : PointShape (hist.pt j) :=
  (segOK_history hist).shape _ (List.getElem_mem j.isLt)

/-- A visit whose spawned child finished at entry is a call after which the caller resumed, or one
after which it failed to resume. -/
theorem atEntry_cases {v : Frame.Run.Visit} {sp : Spawn} (h : spawnOf v = some sp) (ha : sp.atEntry = true) :
    StaysIn v.node = true ∨ EndsOnCall v.node = true := by
  unfold spawnOf at h
  unfold StaysIn EndsOnCall
  rcases hh : v.node.head with o | ⟨pc, s⟩ | ⟨f, res, pc, s⟩ | ⟨f, cr, raw, pc, s⟩ | ⟨f, res, o⟩ |
      ⟨f, cr, raw, o⟩ <;> rw [hh] at h
  · cases h
  · cases h
  · exact .inl rfl
  · cases h; cases ha
  · exact .inr rfl
  · cases h; cases ha

end Blanc.Chain

namespace Jaune

open Blanc.Chain

/-- A frame-entry observation commits together with its root, and every tip is kept. -/
theorem History.observed_kept (hist : History) {j : hist.Place} (obs : hist.Observed j) :
    (hist.pt j).kept = true := by
  rcases obs with tip | ⟨v, hv, _, kept, root⟩
  · exact (point_shape hist j).tipKept tip
  · rw [(point_shape hist j).visitKept v hv, kept, root]
    rfl

end Jaune

namespace Blanc.Chain

open Jaune

/-- A visit whose step spawns nothing stays in its frame or halts it. -/
theorem spawn_none_cases {v : Frame.Run.Visit} (h : spawnOf v = none) :
    StaysIn v.node = true ∨ ∃ out, v.node.head = .halt out := by
  unfold spawnOf at h
  unfold StaysIn
  rcases hh : v.node.head with o | ⟨pc, s⟩ | ⟨f, res, pc, s⟩ | ⟨f, cr, raw, pc, s⟩ | ⟨f, res, o⟩ |
      ⟨f, cr, raw, o⟩ <;> rw [hh] at h
  · exact .inr ⟨o, rfl⟩
  · exact .inl rfl
  all_goals cases h

end Blanc.Chain
