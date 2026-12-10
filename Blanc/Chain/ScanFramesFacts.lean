import Blanc.Chain.ScanFrames
import Jaune.MessageCall.DriverInvariants

/-!
# Proofs of the scan/open-frames invariant

Goal `blanc-uniswap-line-v1`, unit hist-c. The scan's allowances do not matter for which entries
are open: a **shape** scan (`FScan`, `fstep`) keeps of each entry its site, site context, spawn
and the number of entries below it at its site, and the real scan's shape follows it
(`foldl_shape`). The shape scan is then followed through the structure of a history's points:
every operation's points start and end with an empty stack (`Seg`), and inside a root the stack is
the open call sites (`ev_fits`, by induction on the frame run). A frame whose last step is a call
that finished at entry and whose resumption failed (`LastDoneEnd`) leaves that call's entry on top;
for a child frame this never happens unless the child faults (`lastDoneEnd_error`, from Jaune's
stack-room invariant), and a fault is never kept.
-/

namespace Blanc.Chain

open Jaune

/-! ## The shape scan -/

/-- What the shape scan keeps of an entry. -/
structure Shape where
  site : Nat
  ctx : CallContext
  sp : Spawn
  below : Nat

/-- An entry's shape. -/
def Open.shape (e : Open) : Shape := ⟨e.site, e.siteCtx, e.sp, e.snapshot.length⟩

/-- The shape scan's state. -/
structure FScan where
  pos : Nat
  stack : List Shape
  closed : List Shape

/-- The shape of the scan's arrival at a point. -/
def fstep (s : FScan) (pt : Point) : FScan :=
  let st2 := s.stack.dropWhile (·.sp.atEntry)
  let st3 := if pt.closes then st2.drop 1 else st2
  let st4 := match pt.visit with
    | some v => match spawnOf v with
      | some sp => (⟨s.pos, v.node.start.context, sp, st3.length⟩ : Shape) :: st3
      | none => st3
    | none => st3
  ⟨s.pos + 1, st4, s.stack.takeWhile (·.sp.atEntry) ++ (if pt.closes then st2.take 1 else [])⟩

/-- A scan's shape. -/
def Scan.shape (s : Scan) : FScan := ⟨s.pos, s.stack.map Open.shape, s.closed.map Open.shape⟩

/-- Each entry's snapshot has one allowance per entry below it. -/
def Below : List Shape → Prop
  | [] => True
  | e :: es => e.below = es.length ∧ Below es

theorem charge_shape (f : Nat) (st : List Open) : (charge f st).map Open.shape = st.map Open.shape := by
  induction st with
  | nil => rfl
  | cons e es ih =>
    unfold charge
    rcases e with ⟨site, ctx, sp, allow, snap⟩
    rcases allow with _ | a
    · show Open.shape _ :: (charge f es).map Open.shape = _
      rw [ih]; rfl
    · rfl

theorem restoreAllows_shape (snap : List (Option Nat)) (st : List Open) (h : snap.length = st.length) :
    (restoreAllows snap st).map Open.shape = st.map Open.shape := by
  induction st generalizing snap with
  | nil => cases snap <;> rfl
  | cons e es ih =>
    cases snap with
    | nil => cases h
    | cons a as =>
      show Open.shape _ :: (restoreAllows as es).map Open.shape = _
      rw [ih as (Nat.succ.inj h)]; rfl

theorem takeWhile_shape (st : List Open) :
    (st.takeWhile (·.sp.atEntry)).map Open.shape = (st.map Open.shape).takeWhile (·.sp.atEntry) := by
  induction st with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.takeWhile_cons, List.takeWhile_cons]
    show _ = if (Open.shape e).sp.atEntry = true then _ else _
    show List.map Open.shape (if e.sp.atEntry = true then _ else _) = _
    split
    · rename_i hh
      rw [ite_eq_left (show (Open.shape e).sp.atEntry = true from hh), List.map_cons, ih]
    · rename_i hh
      rw [ite_eq_right (show ¬(Open.shape e).sp.atEntry = true from hh), List.map_nil]

theorem dropWhile_shape (st : List Open) :
    (st.dropWhile (·.sp.atEntry)).map Open.shape = (st.map Open.shape).dropWhile (·.sp.atEntry) := by
  induction st with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.dropWhile_cons, List.dropWhile_cons]
    show List.map Open.shape (if e.sp.atEntry = true then _ else _) = if (Open.shape e).sp.atEntry = true then _ else _
    split
    · rename_i hh
      rw [ite_eq_left (show (Open.shape e).sp.atEntry = true from hh)]; exact ih
    · rename_i hh
      rw [ite_eq_right (show ¬(Open.shape e).sp.atEntry = true from hh)]; rfl

theorem below_dropWhile (p : Shape → Bool) : ∀ st : List Shape, Below st → Below (st.dropWhile p)
  | [], _ => trivial
  | e :: es, h => by
    rw [List.dropWhile_cons]
    split
    · exact below_dropWhile p es h.2
    · exact h

theorem below_drop1 : ∀ st : List Shape, Below st → Below (st.drop 1)
  | [], _ => trivial
  | _ :: _, h => h.2

theorem fstep_below (s : FScan) (pt : Point) (h : Below s.stack) : Below (fstep s pt).stack := by
  have h2 := below_dropWhile (·.sp.atEntry) _ h
  have h3 : Below (if pt.closes then (s.stack.dropWhile (·.sp.atEntry)).drop 1
      else s.stack.dropWhile (·.sp.atEntry)) := by
    split
    · exact below_drop1 _ h2
    · exact h2
  unfold fstep
  dsimp only
  split
  · split
    · exact ⟨rfl, h3⟩
    · exact h3
  · exact h3

/-- The charged stack of an arrival (rule 2). -/
def chargedStack (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point) : List Open :=
  match s.prev with
  | some w =>
    if pt.restored = false ∧ start < s.pos ∧ bal pt.world < bal w then charge (bal w - bal pt.world) s.stack
    else s.stack
  | none => s.stack

/-- The rest of an arrival, from the charged stack. -/
def arriveFrom (m tok : Address) (start : Nat) (s : Scan) (pt : Point) (st1 : List Open) : Scan :=
  let markers := st1.takeWhile (·.sp.atEntry)
  let st2 := st1.dropWhile (·.sp.atEntry)
  let (ret, st3) : List Open × List Open :=
    if pt.closes then
      match st2 with
      | e :: es => ([e], if pt.restored then restoreAllows e.snapshot es else es)
      | [] => ([], [])
    else ([], st2)
  let st4 := match pt.visit with
    | some v =>
      match spawnOf v with
      | some sp =>
        { site := s.pos, siteCtx := v.node.start.context, sp,
          allow := if start ≤ s.pos then transferAmount? m tok v.node.start.context sp else none,
          snapshot := allows st3 } :: st3
      | none => st3
    | none => st3
  { pos := s.pos + 1, prev := some pt.world, stack := st4, closed := markers ++ ret }

theorem arrive_eq (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point) :
    arrive m tok bal start s pt = arriveFrom m tok start s pt (chargedStack bal start s pt) := rfl

theorem chargedStack_shape (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point) :
    (chargedStack bal start s pt).map Open.shape = s.stack.map Open.shape := by
  unfold chargedStack
  rcases s.prev with _ | w
  · rfl
  · dsimp only
    split
    · exact charge_shape _ _
    · rfl

theorem arriveFrom_shape (m tok : Address) (start : Nat) (s : Scan) (pt : Point) (st1 : List Open)
    (hs1 : st1.map Open.shape = s.stack.map Open.shape) (h : Below (s.stack.map Open.shape)) :
    (arriveFrom m tok start s pt st1).shape = fstep s.shape pt := by
  have hd := dropWhile_shape st1
  have ht := takeWhile_shape st1
  rw [hs1] at hd ht
  have hb : Below ((st1.dropWhile (·.sp.atEntry)).map Open.shape) := by
    rw [hd]; exact below_dropWhile _ _ h
  unfold arriveFrom fstep Scan.shape
  dsimp only
  revert hd hb
  cases st1.dropWhile (·.sp.atEntry) with
  | nil =>
    intro hd hb
    rw [← hd]
    cases pt.closes <;> cases pt.visit <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, ht, List.map_nil, List.drop_nil, List.take_nil,
        List.append_nil, allows] <;> (try split) <;> rfl
  | cons e es =>
    intro hd hb
    rw [← hd]
    have hl : e.snapshot.length = es.length := by
      have := hb.1
      rw [List.length_map] at this
      exact this
    have hre := restoreAllows_shape _ _ hl
    have hrl : (restoreAllows e.snapshot es).length = es.length := by
      have := congrArg List.length hre
      rw [List.length_map, List.length_map] at this
      exact this
    cases pt.closes <;> cases pt.restored <;> cases pt.visit <;>
      simp only [ite_true, ite_false, Bool.false_eq_true, ht, List.map_cons, List.drop_succ_cons,
        List.drop_zero, List.take_succ_cons, List.take_zero, List.map_append, hre, List.map_nil] <;>
      (try split) <;> simp only [List.map_cons, hre] <;>
      simp only [Open.shape, allows, List.length_map, List.length_cons, hrl]

theorem arrive_shape (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point)
    (h : Below (s.stack.map Open.shape)) :
    (arrive m tok bal start s pt).shape = fstep s.shape pt := by
  rw [arrive_eq]
  exact arriveFrom_shape m tok start s pt _ (chargedStack_shape bal start s pt) h

theorem foldl_shape (m tok : Address) (bal : World → Nat) (start : Nat) :
    ∀ (L : List Point) (s : Scan), Below (s.stack.map Open.shape) →
      (L.foldl (arrive m tok bal start) s).shape = L.foldl fstep s.shape ∧
        Below ((L.foldl (arrive m tok bal start) s).stack.map Open.shape)
  | [], _, h => ⟨rfl, h⟩
  | pt :: L, s, h => by
    have he := arrive_shape m tok bal start s pt h
    have hb : Below ((arrive m tok bal start s pt).stack.map Open.shape) := by
      have := fstep_below s.shape pt h
      rw [← he] at this
      exact this
    obtain ⟨h1, h2⟩ := foldl_shape m tok bal start L _ hb
    refine ⟨?_, h2⟩
    rw [List.foldl_cons, List.foldl_cons, h1, he]

/-! ## Fitting the open frames -/

/-- The shape scan **fits** a point it has just arrived at: its stack's contexts are the point's
open call sites, every entry below the top ran code, and at a kept point every just-closed
entry's context is an open frame. -/
def Fits (s : FScan) (pt : Point) : Prop :=
  s.stack.map (·.ctx) = pt.openSites ∧ (∀ e ∈ s.stack.tail, e.sp.atEntry = false) ∧
    (pt.kept = true → ∀ e ∈ s.closed, e.ctx ∈ pt.openFrames)

/-- The shape scan fits every point of a list, from `s`. -/
def FitsAlong : FScan → List Point → Prop
  | _, [] => True
  | s, pt :: L => Fits (fstep s pt) pt ∧ FitsAlong (fstep s pt) L

theorem fitsAlong_append : ∀ (A B : List Point) (s : FScan),
    FitsAlong s A → FitsAlong (A.foldl fstep s) B → FitsAlong s (A ++ B)
  | [], _, _, _, hB => hB
  | _ :: A, B, _, hA, hB => ⟨hA.1, fitsAlong_append A B _ hA.2 hB⟩

theorem fitsAlong_get : ∀ (L : List Point) (s : FScan), FitsAlong s L →
    ∀ k (hk : k < L.length), Fits ((L.take (k + 1)).foldl fstep s) L[k]
  | [], _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, h, 0, _ => h.1
  | _ :: L, _, h, k + 1, hk => fitsAlong_get L _ h.2 k (Nat.lt_of_succ_lt_succ hk)

/-- A list of points the shape scan crosses from an empty stack to an empty stack, fitting each. -/
def Seg (L : List Point) : Prop :=
  ∀ s : FScan, s.stack = [] → FitsAlong s L ∧ (L.foldl fstep s).stack = []

theorem seg_nil : Seg [] := fun _ h => ⟨trivial, h⟩

theorem seg_append {A B : List Point} (hA : Seg A) (hB : Seg B) : Seg (A ++ B) := fun s h => by
  obtain ⟨h1, h2⟩ := hA s h
  obtain ⟨h3, h4⟩ := hB _ h2
  exact ⟨fitsAlong_append A B s h1 h3, by rw [List.foldl_append]; exact h4⟩

theorem seg_cons {pt : Point} {L : List Point} (h1 : Seg [pt]) (h2 : Seg L) : Seg (pt :: L) :=
  seg_append (A := [pt]) h1 h2

theorem seg_flatMap {α : Type} (f : α → List Point) : ∀ (L : List α), (∀ x ∈ L, Seg (f x)) → Seg (L.flatMap f)
  | [], _ => seg_nil
  | x :: L, h => by
    rw [List.flatMap_cons]
    exact seg_append (h x List.mem_cons_self) (seg_flatMap f L fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- A point outside every frame run: no visit, no return boundary, no open frame. -/
def Neutral (pt : Point) : Prop := pt.visit = none ∧ pt.closes = false ∧ pt.openFrames = []

theorem seg_neutral {pt : Point} (h : Neutral pt) : Seg [pt] := fun s hs => by
  have hf : (fstep s pt).stack = [] ∧ (fstep s pt).closed = [] := by
    unfold fstep
    simp only [hs, h.1, h.2.1, List.dropWhile_nil, List.takeWhile_nil, ite_false, Bool.false_eq_true,
      List.append_nil]
    exact ⟨trivial, trivial⟩
  refine ⟨⟨⟨?_, ?_, ?_⟩, trivial⟩, hf.1⟩
  · rw [hf.1]
    unfold Point.openSites
    rw [h.1, h.2.2]
    rfl
  · rw [hf.1]
    intro e he
    cases he
  · intro _ e he
    rw [hf.2] at he
    cases he

theorem seg_neutrals : ∀ L : List Point, (∀ pt ∈ L, Neutral pt) → Seg L
  | [], _ => seg_nil
  | pt :: L, h => seg_cons (seg_neutral (h pt List.mem_cons_self))
      (seg_neutrals L fun q hq => h q (List.mem_cons_of_mem _ hq))

/-! ## A frame whose resumption fails after a call that finished at entry -/

/-- The frame's last step is a call that finished at entry, after which the caller did not
resume (`Frame.Run.callDoneEnd`). -/
def LastDoneEnd : {r : Frame.Running} → {e : Frame.Run.End} → Frame.Run r e → Prop
  | _, _, .callDoneEnd .. => True
  | _, _, .next _ rest => LastDoneEnd rest
  | _, _, .callDone _ _ _ rest => LastDoneEnd rest
  | _, _, .callRan _ _ _ _ rest => LastDoneEnd rest
  | _, _, .stop _ => False
  | _, _, .halt _ => False
  | _, _, .callRanEnd .. => False

theorem resumeCaller_error_raw {rules : ForkRules} {child : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {out : Except Fault Frame.Exit}
    (hr : resumeCaller rules child p res = .error out) : Frame.rawFinished out = false := by
  cases res with
  | error f => simp only [resumeCaller, Except.error.injEq] at hr; rw [← hr]; rfl
  | ok v =>
    cases h : resume rules p child.checkpoint v with
    | error f => simp only [resumeCaller, h, Except.error.injEq] at hr; rw [← hr]; rfl
    | ok x =>
      rcases x with ⟨reason, st⟩ | st
      · simp only [resumeCaller, h, Except.error.injEq] at hr; rw [← hr]; rfl
      · simp only [resumeCaller, h, reduceCtorEq] at hr

open Jaune.RunInvariants in
theorem resumeCaller_error_fault {rules : ForkRules} {child : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {out : Except Fault Frame.Exit} {c : Nat}
    (hi : StateInvariant c 1 child.checkpoint)
    (hr : resumeCaller rules child p res = .error out) : ∃ f, out = .error f := by
  cases res with
  | error f => simp only [resumeCaller, Except.error.injEq] at hr; exact ⟨f, hr.symm⟩
  | ok v =>
    cases h : resume rules p child.checkpoint v with
    | error f => simp only [resumeCaller, h, Except.error.injEq] at hr; exact ⟨f, hr.symm⟩
    | ok x =>
      have := (resume_invariant hi h).1
      rcases x with ⟨reason, st⟩ | st
      · cases this
      · simp only [resumeCaller, h, reduceCtorEq] at hr

theorem lastDoneEnd_raw {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    ∀ out, e = .exit out → LastDoneEnd t → Frame.rawFinished out = false := by
  induction t with
  | stop => intro _ he; cases he
  | halt => intro _ _ h; exact h.elim
  | next _ _ ih => exact ih
  | callDone _ _ _ _ ih => exact ih
  | callRan _ _ _ _ _ _ ih => exact ih
  | callDoneEnd _ _ hr =>
    intro out heq _
    cases heq
    exact resumeCaller_error_raw hr
  | callRanEnd => intro _ _ h; exact h.elim

open Jaune.RunInvariants in
theorem resumeCaller_invariant {rules : ForkRules} {child : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {state : Frame.State} {c : Nat}
    (hi : StateInvariant c 1 child.checkpoint) (hr : resumeCaller rules child p res = .ok state) :
    StateInvariant c 0 state := by
  cases res with
  | error f => simp only [resumeCaller, reduceCtorEq] at hr
  | ok v =>
    cases h : resume rules p child.checkpoint v with
    | error f => simp only [resumeCaller, h, reduceCtorEq] at hr
    | ok x =>
      obtain ⟨heq, hinv⟩ := resume_invariant hi h
      cases heq
      simp only [resumeCaller, h, Except.ok.injEq] at hr
      rw [← hr]
      exact hinv

open Jaune.RunInvariants in
/-- A frame started in Jaune's stack-room invariant never fails to resume after a call except by
a fault: so a `LastDoneEnd` frame faults. -/
theorem lastDoneEnd_error {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    ∀ c out, e = .exit out → StateInvariant c 0 r.state → LastDoneEnd t → ∃ f, out = .error f := by
  induction t with
  | stop => intro _ _ he; cases he
  | halt => intro _ _ _ _ h; exact h.elim
  | next hs _ ih =>
    intro c out he hi h
    exact ih c out he (step_invariant hi hs) h
  | callDone hs _ hr _ ih =>
    intro c out heq hi h
    exact ih c out heq (resumeCaller_invariant (step_invariant hi hs) hr) h
  | callRan hs _ _ hr _ _ ih =>
    intro c out heq hi h
    exact ih c out heq (resumeCaller_invariant (step_invariant hi hs) hr) h
  | callDoneEnd hs _ hr =>
    intro c out heq hi _
    cases heq
    exact resumeCaller_error_fault (step_invariant hi hs) hr
  | callRanEnd => intro _ _ _ _ h; exact h.elim

/-! ## One arrival, from a split stack -/

theorem split_while : ∀ (M B : List Shape), (∀ e ∈ M, e.sp.atEntry = true) → (∀ e ∈ B, e.sp.atEntry = false) →
    (M ++ B).takeWhile (·.sp.atEntry) = M ∧ (M ++ B).dropWhile (·.sp.atEntry) = B
  | [], [], _, _ => ⟨rfl, rfl⟩
  | [], e :: B, _, hB => by
    have he : e.sp.atEntry = false := hB e List.mem_cons_self
    refine ⟨?_, ?_⟩
    · rw [List.nil_append, List.takeWhile_cons, ite_eq_right (by rw [he]; exact Bool.false_ne_true)]
    · rw [List.nil_append, List.dropWhile_cons, ite_eq_right (by rw [he]; exact Bool.false_ne_true)]
  | e :: M, B, hM, hB => by
    have he : e.sp.atEntry = true := hM e List.mem_cons_self
    obtain ⟨h1, h2⟩ := split_while M B (fun x hx => hM x (List.mem_cons_of_mem _ hx)) hB
    refine ⟨?_, ?_⟩
    · rw [List.cons_append, List.takeWhile_cons, ite_eq_left he, h1]
    · rw [List.cons_append, List.dropWhile_cons, ite_eq_left he, h2]

/-- The arrival at a point from a stack of finished-at-entry markers above entries whose children
ran code. -/
theorem fstep_split {s : FScan} {pt : Point} {M B : List Shape} (hs : s.stack = M ++ B)
    (hM : ∀ e ∈ M, e.sp.atEntry = true) (hB : ∀ e ∈ B, e.sp.atEntry = false) :
    let st3 := if pt.closes then B.drop 1 else B
    (fstep s pt).stack = (match pt.visit with
      | some v => match spawnOf v with
        | some sp => (⟨s.pos, v.node.start.context, sp, st3.length⟩ : Shape) :: st3
        | none => st3
      | none => st3) ∧
    (fstep s pt).closed = M ++ (if pt.closes then B.take 1 else []) ∧ (fstep s pt).pos = s.pos + 1 := by
  obtain ⟨h1, h2⟩ := split_while M B hM hB
  unfold fstep
  rw [hs, h1, h2]
  exact ⟨rfl, rfl, rfl⟩

/-- The stack inside a frame running under `ctx` with enclosing frames `enc`: markers of the
frame's own calls that finished at entry, above one entry per enclosing call whose child ran code. -/
def StackOK (ctx : CallContext) (enc : List CallContext) (st : List Shape) : Prop :=
  ∃ M B, st = M ++ B ∧ (∀ e ∈ M, e.sp.atEntry = true ∧ e.ctx = ctx) ∧ (∀ e ∈ B, e.sp.atEntry = false) ∧
    B.map (·.ctx) = enc

/-- The arrival at a visit of a frame: it fits, and the stack is the enclosing entries with, if
the visit's step spawns, its entry on top. -/
theorem fstep_visit {s : FScan} {pt : Point} {v : Frame.Run.Visit} {ctx : CallContext}
    {enc : List CallContext} (hs : StackOK ctx enc s.stack) (hv : pt.visit = some v)
    (hc : pt.closes = false) (ho : pt.openFrames = ctx :: enc) (hctx : v.node.start.context = ctx) :
    ∃ B, (∀ e ∈ B, e.sp.atEntry = false) ∧ B.map (·.ctx) = enc ∧ Fits (fstep s pt) pt ∧
      (fstep s pt).stack = (match spawnOf v with
        | some sp => (⟨s.pos, ctx, sp, B.length⟩ : Shape) :: B
        | none => B) := by
  obtain ⟨M, B, hst, hM, hB, hBe⟩ := hs
  obtain ⟨h1, h2, -⟩ := fstep_split (pt := pt) hst (fun e he => (hM e he).1) hB
  rw [hc, hv] at h1
  rw [hc] at h2
  simp only [ite_false, Bool.false_eq_true] at h1 h2
  rw [hctx] at h1
  have hos : pt.openSites = match spawnOf v with
      | some _ => ctx :: enc
      | none => enc := by
    unfold Point.openSites
    rw [hv, ho, Option.bind_some]
    cases spawnOf v <;> rfl
  refine ⟨B, hB, hBe, ⟨?_, ?_, ?_⟩, h1⟩
  · rw [h1, hos]
    cases spawnOf v with
    | some sp => rw [List.map_cons, hBe]
    | none => exact hBe
  · rw [h1]
    intro e he
    revert he
    cases spawnOf v with
    | some sp => exact hB e
    | none => exact fun he => hB e (List.mem_of_mem_tail he)
  · intro _ e he
    rw [h2, List.append_nil] at he
    rw [ho, (hM e he).2]
    exact List.mem_cons_self

/-- `fstep_visit` at a frame's own visit point. -/
theorem fstep_visitEv (b : Nat) (c : Bool) (o : List (List Address)) (v : Frame.Run.Visit) {s : FScan}
    (hs : StackOK v.node.start.context v.enclosing s.stack) :
    ∃ B, (∀ e ∈ B, e.sp.atEntry = false) ∧ B.map (·.ctx) = v.enclosing ∧
      Fits (fstep s (eventPoint b c o (.visit v)).1) (eventPoint b c o (.visit v)).1 ∧
      (fstep s (eventPoint b c o (.visit v)).1).stack = (match spawnOf v with
        | some sp => (⟨s.pos, v.node.start.context, sp, B.length⟩ : Shape) :: B
        | none => B) :=
  fstep_visit hs rfl rfl rfl rfl

/-- The arrival at a return boundary: the innermost entry whose child ran code is closed. -/
theorem fstep_exit {s : FScan} {pt : Point} {ctx : CallContext} {enc : List CallContext}
    {Mc : List Shape} {e0 : Shape} {Br : List Shape} (hs : s.stack = Mc ++ e0 :: Br)
    (hM : ∀ e ∈ Mc, e.sp.atEntry = true) (h0 : e0.sp.atEntry = false) (hB : ∀ e ∈ Br, e.sp.atEntry = false)
    (h0c : e0.ctx = ctx) (hBe : Br.map (·.ctx) = enc) (hv : pt.visit = none) (hc : pt.closes = true)
    (ho : pt.openFrames = ctx :: enc) (hk : pt.kept = true → Mc = []) :
    Fits (fstep s pt) pt ∧ (fstep s pt).stack = Br := by
  have hB' : ∀ e ∈ e0 :: Br, e.sp.atEntry = false := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact h0
    · exact hB e he
  obtain ⟨h1, h2, -⟩ := fstep_split (pt := pt) hs hM hB'
  rw [hc, hv] at h1
  rw [hc] at h2
  simp only [ite_true, List.drop_succ_cons, List.drop_zero, List.take_succ_cons, List.take_zero] at h1 h2
  refine ⟨⟨?_, ?_, ?_⟩, h1⟩
  · rw [h1]
    unfold Point.openSites
    rw [hv, ho]
    exact hBe
  · rw [h1]
    intro e he
    exact hB e (List.mem_of_mem_tail he)
  · intro hkt e he
    rw [h2, hk hkt, List.nil_append, List.mem_singleton] at he
    rw [he, ho, h0c]
    exact List.mem_cons_self

/-! ## Inside a root -/

/-- The open-site stacks a list of events hands to the points after it. -/
def outerAfter (b : Nat) (c : Bool) : List (List Address) → List Frame.Run.Event → List (List Address)
  | o, [] => o
  | o, e :: es => outerAfter b c (eventPoint b c o e).2 es

theorem eventPoints_append (b : Nat) (c : Bool) : ∀ (o : List (List Address)) (A B : List Frame.Run.Event),
    eventPoints b c o (A ++ B) = eventPoints b c o A ++ eventPoints b c (outerAfter b c o A) B
  | _, [], _ => rfl
  | o, e :: A, B => by
    rw [List.cons_append, eventPoints, eventPoints, eventPoints_append b c _ A B, List.cons_append]
    rfl

theorem raw_ok_of_resume {rules : ForkRules} {f : Frame} {p : Pending} {raw : Except Fault Frame.Exit}
    {st : Frame.State} (h : resumeCaller rules f p (raw >>= settle f) = .ok st) : ∃ x, raw = .ok x := by
  cases raw with
  | error x => simp only [bind, Except.bind, resumeCaller, reduceCtorEq] at h
  | ok x => exact ⟨x, rfl⟩

theorem raw_ok_of_resume_error {rules : ForkRules} {f : Frame} {p : Pending} {raw : Except Fault Frame.Exit}
    {out : Except Fault Frame.Exit} (h : resumeCaller rules f p (raw >>= settle f) = .error out)
    (ho : ∃ x, out = .ok x) : ∃ x, raw = .ok x := by
  cases raw with
  | error x =>
    simp only [bind, Except.bind, resumeCaller, Except.error.injEq] at h
    obtain ⟨y, hy⟩ := ho
    rw [hy] at h
    cases h
  | ok x => exact ⟨x, rfl⟩

/-- A child that ran code and did not fault leaves no marker. -/
theorem child_no_marker {child : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit}
    (he : enter child = .run cr) (t : Frame.Run cr (.exit raw)) (hraw : ∃ x, raw = .ok x)
    {M : List Shape} (hM : M ≠ [] → LastDoneEnd t) : M = [] := by
  by_contra hne
  obtain ⟨f, hf⟩ := lastDoneEnd_error t 0 raw rfl
    (RunInvariants.enterWith_run_invariant (RunInvariants.Frame.start_invariant child) he) (hM hne)
  obtain ⟨x, hx⟩ := hraw
  rw [hx] at hf
  cases hf

theorem nil_all (P : Shape → Prop) : ∀ e ∈ ([] : List Shape), P e := fun _ h => nomatch h

/-- What the shape scan does across a frame's events. -/
def EvFits {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) : Prop :=
  ∀ (b : Nat) (c : Bool) (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat)
    (o : List (List Address)) (s : FScan),
    (c = true → ∃ x, out = .ok x) → StackOK r.context enc s.stack →
    FitsAlong s (eventPoints b c o (Frame.Run.eventsFrom t path kept fs enc counter)) ∧
    ∃ M B, ((eventPoints b c o (Frame.Run.eventsFrom t path kept fs enc counter)).foldl fstep s).stack = M ++ B ∧
      (∀ e ∈ M, e.sp.atEntry = true) ∧ (M ≠ [] → LastDoneEnd t) ∧ (∀ e ∈ B, e.sp.atEntry = false) ∧
      B.map (·.ctx) = enc

theorem ev_fits : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
    (he : e = .exit out), EvFits (he ▸ t) := by
  intro r e t
  induction t with
  | stop => intro _ he; cases he
  | @halt r0 o0 hs =>
    intro out he
    cases he
    intro b c path kept fs enc counter o s _ hs0
    rw [Frame.Run.eventsFrom]
    obtain ⟨B, hB, hBe, hfit, hst⟩ := fstep_visitEv b c o ⟨⟨_, _, .halt hs⟩, path, kept, fs, enc⟩ hs0
    exact ⟨⟨hfit, trivial⟩, [], B, hst, nil_all _, fun h => absurd rfl h, hB, hBe⟩
  | @next r0 pc0 st0 e0 hs rest ih =>
    intro out he
    cases he
    intro b c path kept fs enc counter o s hc hs0
    rw [Frame.Run.eventsFrom]
    obtain ⟨B, hB, hBe, hfit, hst⟩ := fstep_visitEv b c o ⟨⟨_, _, .next hs rest⟩, path, kept, fs, enc⟩ hs0
    obtain ⟨h1, M', B', h2⟩ := ih out rfl b c path kept false enc counter _ _ hc
      ⟨[], B, hst, nil_all _, hB, hBe⟩
    exact ⟨⟨hfit, h1⟩, M', B', h2⟩
  | @callDone r0 ch0 pd0 pc0 res0 st0 e0 hs he hr rest ih =>
    intro out heq
    cases heq
    intro b c path kept fs enc counter o s hc hs0
    rw [Frame.Run.eventsFrom]
    obtain ⟨B, hB, hBe, hfit, hst⟩ := fstep_visitEv b c o ⟨⟨_, _, .callDone hs he hr rest⟩, path, kept, fs, enc⟩ hs0
    obtain ⟨h1, M', B', h2⟩ := ih out rfl b c path kept false enc (counter + 1) _ _ hc
      ⟨[_], B, hst, fun x hx => by rw [List.mem_singleton] at hx; rw [hx]; exact ⟨rfl, rfl⟩, hB, hBe⟩
    exact ⟨⟨hfit, h1⟩, M', B', h2⟩
  | @callRan r0 f pend pc cr raw st e0 hs he child hr rest ihc ihr =>
    intro out heq
    cases heq
    intro b c path kept fs enc counter o s hc hs0
    rw [Frame.Run.eventsFrom]
    obtain ⟨B, hB, hBe, hfit, hst⟩ := fstep_visitEv b c o ⟨⟨_, _, .callRan hs he child hr rest⟩, path, kept, fs, enc⟩ hs0
    have hraw := raw_ok_of_resume hr
    rw [eventPoints, eventPoints_append, eventPoints]
    have hB1 : ∀ x ∈ (⟨s.pos, r0.context, ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩,
        B.length⟩ : Shape) :: B, x.sp.atEntry = false := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hB x hx
    have hB2 : ((⟨s.pos, r0.context, ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩,
        B.length⟩ : Shape) :: B).map (·.ctx) = r0.context :: enc := by
      rw [List.map_cons, hBe]
    obtain ⟨hc1, Mc, Bc, hcs, hMc, hMcl, hBc, hBce⟩ := ihc raw rfl b c (path ++ [counter])
      (kept && Frame.settlementCommits f raw) true (r0.context :: enc) 0 _ _ (fun _ => hraw)
      ⟨[], _, hst, nil_all _, hB1, hB2⟩
    rcases Bc with _ | ⟨e1, Br⟩
    · cases hBce
    rw [List.map_cons, List.cons.injEq] at hBce
    have hMc0 : Mc = [] := child_no_marker he child hraw hMcl
    obtain ⟨hfx, hsx⟩ := fstep_exit (pt := (eventPoint b c _ (.exit ⟨⟨_, _, .callRan hs he child hr rest⟩,
        path, kept, fs, enc⟩)).1) hcs (fun x hx => hMc x hx)
      (hBc e1 List.mem_cons_self) (fun x hx => hBc x (List.mem_cons_of_mem _ hx)) hBce.1 hBce.2 rfl rfl rfl
      (fun _ => hMc0)
    obtain ⟨h1, M', B', h2⟩ := ihr out rfl b c path kept false enc (counter + 1) _ _ hc
      ⟨[], Br, hsx, nil_all _, fun x hx => hBc x (List.mem_cons_of_mem _ hx), hBce.2⟩
    refine ⟨⟨hfit, fitsAlong_append _ _ _ hc1 ⟨hfx, h1⟩⟩, M', B', ?_⟩
    rw [List.foldl_cons, List.foldl_append, List.foldl_cons]
    exact h2
  | @callDoneEnd r0 ch0 pd0 pc0 res0 o0 hs he hr =>
    intro out heq
    cases heq
    intro b c path kept fs enc counter o s _ hs0
    rw [Frame.Run.eventsFrom]
    obtain ⟨B, hB, hBe, hfit, hst⟩ := fstep_visitEv b c o ⟨⟨_, _, .callDoneEnd hs he hr⟩, path, kept, fs, enc⟩ hs0
    exact ⟨⟨hfit, trivial⟩, [_], B, hst, fun x hx => by rw [List.mem_singleton] at hx; rw [hx],
      fun _ => trivial, hB, hBe⟩
  | @callRanEnd r0 f pend pc cr raw out0 hs he child hr ihc =>
    intro out heq
    cases heq
    intro b c path kept fs enc counter o s hc hs0
    rw [Frame.Run.eventsFrom]
    obtain ⟨B, hB, hBe, hfit, hst⟩ := fstep_visitEv b c o ⟨⟨_, _, .callRanEnd hs he child hr⟩, path, kept, fs, enc⟩ hs0
    rw [eventPoints, eventPoints_append, eventPoints]
    have hB1 : ∀ x ∈ (⟨s.pos, r0.context, ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩,
        B.length⟩ : Shape) :: B, x.sp.atEntry = false := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · rfl
      · exact hB x hx
    have hB2 : ((⟨s.pos, r0.context, ⟨f, raw >>= settle f, false, Frame.settlementCommits f raw⟩,
        B.length⟩ : Shape) :: B).map (·.ctx) = r0.context :: enc := by
      rw [List.map_cons, hBe]
    obtain ⟨hc1, Mc, Bc, hcs, hMc, hMcl, hBc, hBce⟩ := ihc raw rfl b c (path ++ [counter])
      false true (r0.context :: enc) 0 _ _ (fun h => raw_ok_of_resume_error hr (hc h))
      ⟨[], _, hst, nil_all _, hB1, hB2⟩
    rcases Bc with _ | ⟨e1, Br⟩
    · cases hBce
    rw [List.map_cons, List.cons.injEq] at hBce
    obtain ⟨hfx, hsx⟩ := fstep_exit (pt := (eventPoint b c _ (.exit ⟨⟨_, _, .callRanEnd hs he child hr⟩,
        path, kept, fs, enc⟩)).1) hcs (fun x hx => hMc x hx)
      (hBc e1 List.mem_cons_self) (fun x hx => hBc x (List.mem_cons_of_mem _ hx)) hBce.1 hBce.2 rfl rfl rfl
      (fun hk => child_no_marker he child
        (raw_ok_of_resume_error hr (hc (Bool.and_eq_true_iff.mp hk).2)) hMcl)
    refine ⟨⟨hfit, fitsAlong_append _ _ _ hc1 ⟨hfx, trivial⟩⟩, [], Br, ?_, nil_all _,
      fun h => absurd rfl h, fun x hx => hBc x (List.mem_cons_of_mem _ hx), hBce.2⟩
    rw [List.foldl_cons, List.foldl_append, List.foldl_cons]
    exact hsx

/-! ## Every operation's points -/

/-- The arrival at a point outside every frame from a stack of markers: it drops them. -/
theorem fstep_drop {s : FScan} {pt : Point} {M : List Shape} (hs : s.stack = M)
    (hM : ∀ e ∈ M, e.sp.atEntry = true) (hv : pt.visit = none) (hc : pt.closes = false)
    (ho : pt.openFrames = []) (hk : pt.kept = true → M = []) :
    Fits (fstep s pt) pt ∧ (fstep s pt).stack = [] := by
  obtain ⟨h1, h2, -⟩ := fstep_split (pt := pt) (B := []) (by rw [List.append_nil]; exact hs) hM (nil_all _)
  rw [hc, hv] at h1
  rw [hc] at h2
  simp only [ite_false, Bool.false_eq_true, List.append_nil] at h1 h2
  refine ⟨⟨?_, ?_, ?_⟩, h1⟩
  · rw [h1]
    unfold Point.openSites
    rw [hv, ho]
    rfl
  · rw [h1]
    exact nil_all _
  · intro hkt e he
    rw [h2, hk hkt] at he
    cases he


theorem rawFinished_ok {out : Except Fault Frame.Exit} (h : Frame.rawFinished out = true) : ∃ x, out = .ok x := by
  cases out with
  | error f => cases h
  | ok x => exact ⟨x, rfl⟩

theorem seg_root (b : Nat) (root : TopLevel.Execution) : Seg (rootPoints b root) := by
  intro s hs
  unfold rootPoints
  dsimp only
  have hc : Frame.settlementCommits root.frame root.outcome = true → ∃ x, root.outcome = .ok x :=
    fun h => rawFinished_ok (Frame.raw_commits_of_settlementCommits h)
  obtain ⟨h1, M, B, h2, hM, hMl, hB, hBe⟩ := ev_fits root.run root.outcome rfl b
    (Frame.settlementCommits root.frame root.outcome) [] true true [] 0 [] s hc
    ⟨[], [], by rw [hs]; rfl, nil_all _, nil_all _, rfl⟩
  have hB0 : B = [] := List.map_eq_nil_iff.mp hBe
  subst hB0
  rw [List.append_nil] at h2
  have hk : Frame.settlementCommits root.frame root.outcome = true → M = [] := by
    intro hcm
    by_contra hne
    have h3 := lastDoneEnd_raw root.run root.outcome rfl (hMl hne)
    rw [Frame.raw_commits_of_settlementCommits hcm] at h3
    cases h3
  rw [Frame.Run.events]
  refine ⟨fitsAlong_append _ _ _ h1 ⟨(fstep_drop h2 hM (by rfl) (by rfl) (by rfl) hk).1,
    (seg_neutral ⟨rfl, rfl, rfl⟩ _ (fstep_drop h2 hM (by rfl) (by rfl) (by rfl) hk).2).1⟩, ?_⟩
  rw [List.foldl_append]
  exact (seg_neutral ⟨rfl, rfl, rfl⟩ _ (fstep_drop h2 hM (by rfl) (by rfl) (by rfl) hk).2).2

theorem seg_top (b : Nat) (run : TopLevel.Result) : Seg (topPoints b run) := by
  cases run with
  | refused _ => exact seg_nil
  | frame f _ _ =>
    unfold topPoints
    refine seg_cons (seg_neutral ⟨rfl, rfl, rfl⟩) ?_
    cases f.topLevelExecution? with
    | some r => exact seg_root b _
    | none => exact seg_neutral ⟨rfl, rfl, rfl⟩

theorem seg_tx (b : Nat) (run : Transaction.Result) : Seg (txPoints b run) := by
  unfold txPoints
  dsimp only
  refine seg_cons (seg_neutral ⟨rfl, rfl, rfl⟩) (seg_cons (seg_neutral ⟨rfl, rfl, rfl⟩) ?_)
  refine seg_append (seg_append (seg_append (seg_top b _) (seg_neutrals _ ?_)) (seg_neutrals _ ?_))
    (seg_neutrals _ ?_)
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

theorem seg_op (b : Nat) (σ : State) (op : Body.OperationResult) : Seg (opPoints b σ op) := by
  cases op with
  | systemCall _ _ sr => exact seg_cons (seg_neutral ⟨rfl, rfl, rfl⟩) (seg_top b _)
  | requestCall _ _ _ sr => exact seg_cons (seg_neutral ⟨rfl, rfl, rfl⟩) (seg_top b _)
  | transaction run => exact seg_tx b run
  | withdrawals _ ws =>
    refine seg_neutrals _ fun pt hpt => ?_
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt
    exact ⟨rfl, rfl, rfl⟩
  | rewards _ _ _ => exact seg_neutral ⟨rfl, rfl, rfl⟩
  | depositRequests _ => exact seg_nil
  | buildAccessList _ => exact seg_nil
  | checkAccessListLimit => exact seg_nil

theorem seg_ops (b : Nat) : ∀ (σ : State) (ops : List Body.OperationResult), Seg (opsPoints b σ ops)
  | _, [] => seg_nil
  | σ, op :: ops => seg_append (seg_op b σ op) (seg_ops b _ ops)

theorem seg_history (hist : History) : Seg hist.points := by
  unfold History.points
  refine seg_cons (seg_neutral ⟨rfl, rfl, rfl⟩) (seg_flatMap _ _ fun x _ => ?_)
  exact seg_append (seg_ops _ _ _) (seg_neutral ⟨rfl, rfl, rfl⟩)

/-! ## Where each entry was opened -/

/-- An entry the shape scan holds after an arrival was held before it, or was opened by it. -/
theorem fstep_mem {s : FScan} {pt : Point} {e : Shape} (h : e ∈ (fstep s pt).stack ++ (fstep s pt).closed) :
    e ∈ s.stack ∨ (e.site = s.pos ∧ ∃ v, pt.visit = some v ∧ spawnOf v = some e.sp ∧
      e.ctx = v.node.start.context) := by
  have hsub3 : ∀ x ∈ (if pt.closes then (s.stack.dropWhile (·.sp.atEntry)).drop 1
      else s.stack.dropWhile (·.sp.atEntry)), x ∈ s.stack := by
    intro x hx
    split at hx
    · exact (List.dropWhile_suffix _).subset (List.drop_subset _ _ hx)
    · exact (List.dropWhile_suffix _).subset hx
  unfold fstep at h
  dsimp only at h
  rcases List.mem_append.mp h with h | h
  · revert h
    rcases hv : pt.visit with _ | v
    · exact fun h => .inl (hsub3 e h)
    · dsimp only
      rcases hsp : spawnOf v with _ | sp
      · exact fun h => .inl (hsub3 e h)
      · intro h
        rcases List.mem_cons.mp h with rfl | h
        · exact .inr ⟨rfl, v, rfl, hsp, rfl⟩
        · exact .inl (hsub3 e h)
  · rcases List.mem_append.mp h with h | h
    · exact .inl ((List.takeWhile_prefix _).subset h)
    · split at h
      · exact .inl ((List.dropWhile_suffix _).subset (List.take_subset _ _ h))
      · cases h

/-- The initial shape scan. -/
def FScan.init : FScan := ⟨0, [], []⟩

theorem prov (L : List Point) : ∀ n, n ≤ L.length →
    ((L.take n).foldl fstep FScan.init).pos = n ∧
    ∀ e ∈ ((L.take n).foldl fstep FScan.init).stack ++ ((L.take n).foldl fstep FScan.init).closed,
      e.site < n ∧ ∃ pt v, L[e.site]? = some pt ∧ pt.visit = some v ∧ spawnOf v = some e.sp ∧
        e.ctx = v.node.start.context
  | 0, _ => ⟨rfl, fun e he => by simp only [List.take_zero, List.foldl_nil, FScan.init, List.append_nil] at he; cases he⟩
  | n + 1, hn => by
    obtain ⟨hp, hm⟩ := prov L n (Nat.le_of_succ_le hn)
    have hlt : n < L.length := hn
    rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    refine ⟨show ((L.take n).foldl fstep FScan.init).pos + 1 = n + 1 by rw [hp], fun e he => ?_⟩
    rcases fstep_mem he with h | ⟨hs, v, hv, hsp, hc⟩
    · obtain ⟨h1, h2⟩ := hm e (List.mem_append_left _ h)
      exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · rw [hp] at hs
      rw [hs]
      exact ⟨Nat.lt_succ_self n, L[n], v, List.getElem?_eq_getElem hlt, hv, hsp, hc⟩

/-! ## The statements -/

theorem openSites_sub {pt : Point} {x : CallContext} (h : x ∈ pt.openSites) : x ∈ pt.openFrames := by
  unfold Point.openSites at h
  split at h
  · exact h
  · exact List.mem_of_mem_tail h

/-- **The scan and the open frames.** -/
theorem scan_frames : ScanFramesStatement := by
  intro m tok bal start hist j
  dsimp only
  have hsh := (foldl_shape m tok bal start (hist.points.take (j.val + 1)) {} trivial).1
  have hfit := fitsAlong_get hist.points FScan.init (seg_history hist FScan.init rfl).1 j.val j.isLt
  have hpv := prov hist.points (j.val + 1) j.isLt
  have hpt : hist.points[j.val] = hist.pt j := rfl
  rw [hpt] at hfit
  unfold scanAt
  generalize hS : (hist.points.take (j.val + 1)).foldl (arrive m tok bal start) {} = S at hsh
  have hF : (hist.points.take (j.val + 1)).foldl fstep FScan.init = S.shape := hsh.symm
  rw [hF] at hfit hpv
  obtain ⟨f1, f2, f3⟩ := hfit
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← f1]
    unfold Scan.shape
    rw [List.map_map]
    rfl
  · intro e he
    apply f2 e.shape
    show e.shape ∈ (S.stack.map Open.shape).tail
    rw [← List.map_tail]
    exact List.mem_map_of_mem he
  · intro e he
    have he' : e.shape ∈ S.shape.stack ++ S.shape.closed := by
      unfold Scan.shape
      rw [← List.map_append]
      exact List.mem_map_of_mem he
    obtain ⟨h1, pt, v, h2, h3, h4, h5⟩ := hpv.2 e.shape he'
    exact ⟨Nat.le_of_lt_succ h1, pt, v, h2, h3, h4, h5⟩
  · intro hk e he
    exact f3 hk e.shape (List.mem_map_of_mem he)

/-- **No site of the rooted contract is open in the scan at its root.** -/
theorem scan_quiet : ScanQuietStatement := by
  intro a code store hist p hr m tok bal start e he
  obtain ⟨h1, -, -, h4⟩ := scan_frames m tok bal start hist p
  obtain ⟨hk, hof, -⟩ := hr.2
  have hin : e.siteCtx ∈ (hist.pt p).openFrames := by
    rcases List.mem_append.mp he with he | he
    · apply openSites_sub
      rw [← h1]
      exact List.mem_map_of_mem he
    · exact h4 hk e he
  unfold RunsAs
  exact beq_eq_false_iff_ne.mpr (hof _ hin)

end Blanc.Chain
