import Blanc.Chain.SpineBridge

namespace Blanc.Chain

open Jaune

theorem eventsFrom_length {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat),
      (Frame.Run.eventsFrom t path kept fs enc counter).length = evLen t := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat),
      (Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter).length = evLen (he ▸ t) from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he path kept fs enc counter
    cases he
    rw [Frame.Run.eventsFrom, evLen]
    rfl
  | next hs rest ih =>
    intro out he path kept fs enc counter
    subst he
    rw [Frame.Run.eventsFrom, evLen, List.length_cons, ih out rfl]
  | callDone hs he' hr rest ih =>
    intro out he path kept fs enc counter
    subst he
    rw [Frame.Run.eventsFrom, evLen, List.length_cons, ih out rfl]
  | callRan hs he' child hr rest ihc ih =>
    intro out he path kept fs enc counter
    subst he
    rw [Frame.Run.eventsFrom, evLen, List.length_cons, List.length_append, List.length_cons,
      ihc _ rfl, ih out rfl]
    change evLen child + (evLen rest + 1) + 1 = evLen child + 2 + evLen rest
    omega
  | callDoneEnd hs he' hr =>
    intro out he path kept fs enc counter
    cases he
    rw [Frame.Run.eventsFrom, evLen]
    rfl
  | callRanEnd hs he' child hr ihc =>
    intro out he path kept fs enc counter
    cases he
    rw [Frame.Run.eventsFrom, evLen, List.length_cons, List.length_append, ihc _ rfl]
    rfl

/-- What two consecutive spine offsets `d`, `d'` satisfy in a list of events `E`, for a node whose
step is (`ran = true`) or is not a call whose child ran code, with visit `v`. -/
def SuccFacts (E : List Frame.Run.Event) (path : List Nat) (v : Frame.Run.Visit) (ran : Bool) (d d' : Nat) :
    Prop :=
  (ran = false → d' = d + 1) ∧
    (ran = true → d + 1 < d' ∧ E[d' - 1]? = some (Frame.Run.Event.exit v) ∧
      ∀ e, d < e → e + 1 < d' → ∃ ev, E[e]? = some ev ∧ path.length < (eventPath ev).length ∧
        path <+: eventPath ev)

theorem getElem?_append_shift {α : Type} (pre L : List α) (d : Nat) :
    (pre ++ L)[d + pre.length]? = L[d]? := by
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel]

theorem succFacts_shift {E pre : List Frame.Run.Event} {path : List Nat} {v : Frame.Run.Visit} {ran : Bool}
    {d d' : Nat} (h : SuccFacts E path v ran d d') :
    SuccFacts (pre ++ E) path v ran (d + pre.length) (d' + pre.length) := by
  refine ⟨fun hr => by rw [h.1 hr]; omega, fun hr => ?_⟩
  obtain ⟨hlt, hex, hbet⟩ := h.2 hr
  refine ⟨by omega, ?_, ?_⟩
  · have : d' + pre.length - 1 = (d' - 1) + pre.length := by omega
    rw [this, getElem?_append_shift]
    exact hex
  · intro e he1 he2
    obtain ⟨ev, hev, h1, h2⟩ := hbet (e - pre.length) (by omega) (by omega)
    refine ⟨ev, ?_, h1, h2⟩
    have : e = (e - pre.length) + pre.length := by omega
    rw [this, getElem?_append_shift]
    exact hev

theorem spineVisit_succ (n : Frame.Run.Node) (path : List Nat) (kept fs : Bool) (enc : List CallContext)
    (m : Nat) : spineVisit n path kept fs enc (m + 1) = spineVisit n path kept false enc m := by
  cases m <;> rfl

theorem spinePos_zero {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    (spinePos t)[0]? = some 0 := by
  cases t <;> rw [spinePos] <;> rfl

theorem spine_zero {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    (Frame.Run.spine t)[0]? = some ⟨r, out, t⟩ := by
  cases t <;> rw [Frame.Run.spine] <;> rfl

/-- The spine node visits and their succession, in the events of any run. -/
theorem spine_events {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat) (m : Nat)
      (n : Frame.Run.Node) (d : Nat), (Frame.Run.spine t)[m]? = some n → (spinePos t)[m]? = some d →
      (Frame.Run.eventsFrom t path kept fs enc counter)[d]? =
          some (Frame.Run.Event.visit (spineVisit n path kept fs enc m)) ∧
        ∀ d', (spinePos t)[m + 1]? = some d' →
          SuccFacts (Frame.Run.eventsFrom t path kept fs enc counter) path (spineVisit n path kept fs enc m)
            (IsRanCall n) d d' := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), ∀ (path : List Nat) (kept fs : Bool) (enc : List CallContext) (counter : Nat)
      (m : Nat) (n : Frame.Run.Node) (d : Nat), (Frame.Run.spine (he ▸ t))[m]? = some n →
      (spinePos (he ▸ t))[m]? = some d →
      (Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter)[d]? =
          some (Frame.Run.Event.visit (spineVisit n path kept fs enc m)) ∧
        ∀ d', (spinePos (he ▸ t))[m + 1]? = some d' →
          SuccFacts (Frame.Run.eventsFrom (he ▸ t) path kept fs enc counter) path
            (spineVisit n path kept fs enc m) (IsRanCall n) d d' from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he path kept fs enc counter m n d hsp hP
    cases he
    rw [Frame.Run.spine] at hsp
    rw [spinePos] at hP ⊢
    rcases m with _ | m
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp hP
      subst hsp hP
      refine ⟨by rw [Frame.Run.eventsFrom]; rfl, fun d' hd' => ?_⟩
      simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hd'
    · simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hsp
  | callDoneEnd hs he' hr =>
    intro out he path kept fs enc counter m n d hsp hP
    cases he
    rw [Frame.Run.spine] at hsp
    rw [spinePos] at hP ⊢
    rcases m with _ | m
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp hP
      subst hsp hP
      refine ⟨by rw [Frame.Run.eventsFrom]; rfl, fun d' hd' => ?_⟩
      simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hd'
    · simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hsp
  | callRanEnd hs he' child hr ihc =>
    intro out he path kept fs enc counter m n d hsp hP
    cases he
    rw [Frame.Run.spine] at hsp
    rw [spinePos] at hP ⊢
    rcases m with _ | m
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp hP
      subst hsp hP
      refine ⟨by rw [Frame.Run.eventsFrom]; rfl, fun d' hd' => ?_⟩
      simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hd'
    · simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at hsp
  | next hs rest ih =>
    intro out he path kept fs enc counter m n d hsp hP
    subst he
    rw [Frame.Run.spine] at hsp
    rw [spinePos] at hP ⊢
    rw [Frame.Run.eventsFrom, ← List.singleton_append]
    rcases m with _ | m
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp hP
      subst hsp hP
      refine ⟨rfl, fun d' hd' => ?_⟩
      rw [List.getElem?_cons_succ, List.getElem?_map, spinePos_zero rest] at hd'
      cases hd'
      exact ⟨fun _ => rfl, fun h => nomatch h⟩
    · rw [List.getElem?_cons_succ] at hsp hP
      rw [List.getElem?_map] at hP
      obtain ⟨d0, hd0, rfl⟩ := Option.map_eq_some_iff.mp hP
      obtain ⟨hv, hs'⟩ := ih out rfl path kept false enc counter m n d0 hsp hd0
      rw [spineVisit_succ]
      refine ⟨?_, fun d' hd' => ?_⟩
      · exact (getElem?_append_shift _ _ d0).trans hv
      · rw [List.getElem?_cons_succ, List.getElem?_map] at hd'
        obtain ⟨d1, hd1, rfl⟩ := Option.map_eq_some_iff.mp hd'
        exact succFacts_shift (pre := [_]) (hs' d1 hd1)
  | callDone hs he' hr rest ih =>
    intro out he path kept fs enc counter m n d hsp hP
    subst he
    rw [Frame.Run.spine] at hsp
    rw [spinePos] at hP ⊢
    rw [Frame.Run.eventsFrom, ← List.singleton_append]
    rcases m with _ | m
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp hP
      subst hsp hP
      refine ⟨rfl, fun d' hd' => ?_⟩
      rw [List.getElem?_cons_succ, List.getElem?_map, spinePos_zero rest] at hd'
      cases hd'
      exact ⟨fun _ => rfl, fun h => nomatch h⟩
    · rw [List.getElem?_cons_succ] at hsp hP
      rw [List.getElem?_map] at hP
      obtain ⟨d0, hd0, rfl⟩ := Option.map_eq_some_iff.mp hP
      obtain ⟨hv, hs'⟩ := ih out rfl path kept false enc (counter + 1) m n d0 hsp hd0
      rw [spineVisit_succ]
      refine ⟨?_, fun d' hd' => ?_⟩
      · exact (getElem?_append_shift _ _ d0).trans hv
      · rw [List.getElem?_cons_succ, List.getElem?_map] at hd'
        obtain ⟨d1, hd1, rfl⟩ := Option.map_eq_some_iff.mp hd'
        exact succFacts_shift (pre := [_]) (hs' d1 hd1)
  | callRan hs he' child hr rest ihc ih =>
    intro out he path kept fs enc counter m n d hsp hP
    subst he
    rw [Frame.Run.spine] at hsp
    rw [spinePos] at hP ⊢
    rw [Frame.Run.eventsFrom]
    rename_i r0 f0 p0 pc0 cr0 raw0 st0
    have hlen : (Frame.Run.eventsFrom child (path ++ [counter]) (kept && Frame.settlementCommits f0 raw0) true
        (r0.context :: enc) 0).length = evLen child := eventsFrom_length child _ _ _ _ _
    have hsplit : ∀ (Ec Er : List Frame.Run.Event) (x y : Frame.Run.Event),
        x :: (Ec ++ y :: Er) = (x :: Ec ++ [y]) ++ Er := by
      intro Ec Er x y
      simp only [List.cons_append, List.append_assoc, List.nil_append]
    rw [hsplit]
    rcases m with _ | m
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hsp hP
      subst hsp hP
      refine ⟨rfl, fun d' hd' => ?_⟩
      rw [List.getElem?_cons_succ, List.getElem?_map, spinePos_zero rest] at hd'
      obtain rfl : d' = evLen child + 2 := by
        simp only [Option.map_some, Option.some.injEq] at hd'
        omega
      refine ⟨(fun h => nomatch h), fun _ => ?_⟩
      refine ⟨by omega, ?_, ?_⟩
      · rw [List.getElem?_append_left (by simp only [List.length_cons, List.length_append, List.length_nil, hlen]; omega)]
        rw [List.getElem?_append_right (by simp only [List.length_cons]; omega)]
        simp only [List.length_cons, hlen]
        rw [show evLen child + 2 - 1 - (evLen child + 1) = 0 by omega]
        rfl
      · intro e h1 h2
        rw [List.getElem?_append_left (by simp only [List.length_cons, List.length_append, List.length_nil, hlen]; omega)]
        rw [List.getElem?_append_left (by simp only [List.length_cons, hlen]; omega)]
        obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
        rw [List.getElem?_cons_succ]
        have he'' : e' < (Frame.Run.eventsFrom child (path ++ [counter]) (kept && Frame.settlementCommits f0 raw0) true
            (r0.context :: enc) 0).length := by rw [hlen]; omega
        refine ⟨_, List.getElem?_eq_getElem he'', ?_⟩
        have hp := eventsFrom_paths child _ _ _ _ _ _ (List.getElem_mem he'')
        refine ⟨?_, (List.prefix_append path [counter]).trans hp⟩
        have := hp.length_le
        simp only [List.length_append, List.length_singleton] at this
        omega
    · rw [List.getElem?_cons_succ] at hsp hP
      rw [List.getElem?_map] at hP
      obtain ⟨d0, hd0, rfl⟩ := Option.map_eq_some_iff.mp hP
      obtain ⟨hv, hs'⟩ := ih out rfl path kept false enc (counter + 1) m n d0 hsp hd0
      have hpl : (Frame.Run.Event.visit ⟨⟨r0, out, Frame.Run.callRan hs he' child hr rest⟩, path, kept, fs, enc⟩ ::
          Frame.Run.eventsFrom child (path ++ [counter]) (kept && Frame.settlementCommits f0 raw0) true
            (r0.context :: enc) 0 ++ [Frame.Run.Event.exit ⟨⟨r0, out, Frame.Run.callRan hs he' child hr rest⟩, path, kept, fs, enc⟩]).length =
          evLen child + 2 := by
        simp only [List.length_cons, List.length_append, List.length_nil, hlen]
      rw [spineVisit_succ]
      refine ⟨?_, fun d' hd' => ?_⟩
      · rw [← hpl]
        exact (getElem?_append_shift _ _ d0).trans hv
      · rw [List.getElem?_cons_succ, List.getElem?_map] at hd'
        obtain ⟨d1, hd1, rfl⟩ := Option.map_eq_some_iff.mp hd'
        have := succFacts_shift (pre := (Frame.Run.Event.visit ⟨⟨r0, out, Frame.Run.callRan hs he' child hr rest⟩, path, kept, fs, enc⟩ ::
          Frame.Run.eventsFrom child (path ++ [counter]) (kept && Frame.settlementCommits f0 raw0) true
            (r0.context :: enc) 0 ++ [Frame.Run.Event.exit ⟨⟨r0, out, Frame.Run.callRan hs he' child hr rest⟩, path, kept, fs, enc⟩])) (hs' d1 hd1)
        rw [hpl] at this
        exact this

theorem spinePos_length {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    (spinePos t).length = (Frame.Run.spine t).length := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), (spinePos (he ▸ t)).length = (Frame.Run.spine (he ▸ t)).length from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs => intro out he; cases he; rw [spinePos, Frame.Run.spine]; rfl
  | callDoneEnd hs he' hr => intro out he; cases he; rw [spinePos, Frame.Run.spine]; rfl
  | callRanEnd hs he' child hr ihc => intro out he; cases he; rw [spinePos, Frame.Run.spine]; rfl
  | next hs rest ih =>
    intro out he; subst he
    rw [spinePos, Frame.Run.spine, List.length_cons, List.length_cons, List.length_map, ih out rfl]
  | callDone hs he' hr rest ih =>
    intro out he; subst he
    rw [spinePos, Frame.Run.spine, List.length_cons, List.length_cons, List.length_map, ih out rfl]
  | callRan hs he' child hr rest ihc ih =>
    intro out he; subst he
    rw [spinePos, Frame.Run.spine, List.length_cons, List.length_cons, List.length_map, ih out rfl]

theorem spine_context {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    ∀ n ∈ Frame.Run.spine t, n.start.context = r.context := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), ∀ n ∈ Frame.Run.spine (he ▸ t), n.start.context = r.context from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he n hn; cases he; rw [Frame.Run.spine] at hn
    rcases List.mem_singleton.mp hn with rfl; rfl
  | callDoneEnd hs he' hr =>
    intro out he n hn; cases he; rw [Frame.Run.spine] at hn
    rcases List.mem_singleton.mp hn with rfl; rfl
  | callRanEnd hs he' child hr ihc =>
    intro out he n hn; cases he; rw [Frame.Run.spine] at hn
    rcases List.mem_singleton.mp hn with rfl; rfl
  | next hs rest ih =>
    intro out he n hn; subst he; rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · rfl
    · exact ih out rfl n hn
  | callDone hs he' hr rest ih =>
    intro out he n hn; subst he; rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · rfl
    · exact ih out rfl n hn
  | callRan hs he' child hr rest ihc ih =>
    intro out he n hn; subst he; rw [Frame.Run.spine] at hn
    rcases List.mem_cons.mp hn with rfl | hn
    · rfl
    · exact ih out rfl n hn

theorem spine_next {r : Frame.Running} {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out)) :
    ∀ m n n', (Frame.Run.spine t)[m]? = some n → (Frame.Run.spine t)[m + 1]? = some n' →
      n.parentNext = some n' := by
  suffices aux : ∀ {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) (out : Except Fault Frame.Exit)
      (he : e = .exit out), ∀ m n n', (Frame.Run.spine (he ▸ t))[m]? = some n →
        (Frame.Run.spine (he ▸ t))[m + 1]? = some n' → n.parentNext = some n' from aux t out rfl
  intro r e t
  induction t with
  | stop => intro out he; cases he
  | halt hs =>
    intro out he m n n' h1 h2; cases he; rw [Frame.Run.spine] at h2
    simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h2
  | callDoneEnd hs he' hr =>
    intro out he m n n' h1 h2; cases he; rw [Frame.Run.spine] at h2
    simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h2
  | callRanEnd hs he' child hr ihc =>
    intro out he m n n' h1 h2; cases he; rw [Frame.Run.spine] at h2
    simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h2
  | next hs rest ih =>
    intro out he m n n' h1 h2; subst he; rw [Frame.Run.spine] at h1 h2
    rcases m with _ | m
    · rw [List.getElem?_cons_zero, Option.some.injEq] at h1
      rw [List.getElem?_cons_succ, spine_zero rest, Option.some.injEq] at h2
      subst h1 h2; rfl
    · rw [List.getElem?_cons_succ] at h1 h2
      exact ih out rfl m n n' h1 h2
  | callDone hs he' hr rest ih =>
    intro out he m n n' h1 h2; subst he; rw [Frame.Run.spine] at h1 h2
    rcases m with _ | m
    · rw [List.getElem?_cons_zero, Option.some.injEq] at h1
      rw [List.getElem?_cons_succ, spine_zero rest, Option.some.injEq] at h2
      subst h1 h2; rfl
    · rw [List.getElem?_cons_succ] at h1 h2
      exact ih out rfl m n n' h1 h2
  | callRan hs he' child hr rest ihc ih =>
    intro out he m n n' h1 h2; subst he; rw [Frame.Run.spine] at h1 h2
    rcases m with _ | m
    · rw [List.getElem?_cons_zero, Option.some.injEq] at h1
      rw [List.getElem?_cons_succ, spine_zero rest, Option.some.injEq] at h2
      subst h1 h2; rfl
    · rw [List.getElem?_cons_succ] at h1 h2
      exact ih out rfl m n n' h1 h2

/-- **The spine in the events** (`SpineEventsStatement`). -/
theorem spine_in_events : SpineEventsStatement := by
  intro r out t path kept fs enc counter
  refine ⟨eventsFrom_length t path kept fs enc counter, spinePos_length t, spine_context t, spine_next t,
    fun m n d h1 h2 => (spine_events t path kept fs enc counter m n d h1 h2).1, ?_⟩
  intro m n d d' h1 h2 h3
  exact (spine_events t path kept fs enc counter m n d h1 h2).2 d' h3

/-! ## Every visit lies in a root's event points -/

/-- Every visit of `L` lies in the event points of a root `L` contains, at its event's position. -/
def VisitsInRoots (L : List Point) : Prop :=
  ∀ (j : Nat) (pt : Point) (v : Frame.Run.Visit), L[j]? = some pt → pt.visit = some v →
    ∃ X Y b root, L = X ++ rootPoints b root ++ Y ∧ X.length ≤ j ∧
      (Frame.Run.events root.run)[j - X.length]? = some (Frame.Run.Event.visit v) ∧
      (pt.rootCommits = Frame.settlementCommits root.frame root.outcome ∧
        ∃ o, pt = (eventPoint b (Frame.settlementCommits root.frame root.outcome) o (.visit v)).1)

theorem vir_nil : VisitsInRoots [] := fun j pt v h => by
  rw [List.getElem?_nil] at h; cases h

theorem vir_of_none {L : List Point} (h : ∀ pt ∈ L, pt.visit = none) : VisitsInRoots L := by
  intro j pt v hj hv
  rw [h pt (List.mem_of_getElem? hj)] at hv
  cases hv

theorem vir_append {A B : List Point} (hA : VisitsInRoots A) (hB : VisitsInRoots B) :
    VisitsInRoots (A ++ B) := by
  intro j pt v hj hv
  by_cases hl : j < A.length
  · rw [List.getElem?_append_left hl] at hj
    obtain ⟨X, Y, b, root, hA', h1, h2, h3⟩ := hA j pt v hj hv
    exact ⟨X, Y ++ B, b, root, by rw [hA']; simp only [List.append_assoc], h1, h2, h3⟩
  · rw [List.getElem?_append_right (by omega)] at hj
    obtain ⟨X, Y, b, root, hB', h1, h2, h3⟩ := hB (j - A.length) pt v hj hv
    refine ⟨A ++ X, Y, b, root, by rw [hB']; simp only [List.append_assoc], ?_, ?_, h3⟩
    · rw [List.length_append]; omega
    · rw [List.length_append, show j - (A.length + X.length) = j - A.length - X.length by omega]
      exact h2

theorem vir_cons_none {pt : Point} {L : List Point} (hp : pt.visit = none) (h : VisitsInRoots L) :
    VisitsInRoots (pt :: L) := by
  rw [← List.singleton_append]
  exact vir_append (vir_of_none fun x hx => by rcases List.mem_singleton.mp hx with rfl; exact hp) h

theorem vir_flatMap {α : Type} (f : α → List Point) :
    ∀ (l : List α), (∀ x ∈ l, VisitsInRoots (f x)) → VisitsInRoots (l.flatMap f)
  | [], _ => by rw [List.flatMap_nil]; exact vir_nil
  | x :: l, h => by
    rw [List.flatMap_cons]
    exact vir_append (h x (List.mem_cons_self ..)) (vir_flatMap f l fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem eventPoint_visit (b : Nat) (c : Bool) (o : List (List Address)) (e : Frame.Run.Event)
    (v : Frame.Run.Visit) (h : (eventPoint b c o e).1.visit = some v) :
    e = Frame.Run.Event.visit v ∧ (eventPoint b c o e).1.rootCommits = c := by
  cases e with
  | visit w =>
    simp only [eventPoint, Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩
  | exit w =>
    unfold eventPoint at h
    dsimp only at h
    split at h <;> cases h

theorem eventPoints_getElem (b : Nat) (c : Bool) :
    ∀ (E : List Frame.Run.Event) (o : List (List Address)) (k : Nat) (pt : Point),
      (eventPoints b c o E)[k]? = some pt → ∃ o' e, E[k]? = some e ∧ pt = (eventPoint b c o' e).1
  | [], _, k, pt, h => by rw [eventPoints, List.getElem?_nil] at h; cases h
  | e :: es, o, k, pt, h => by
    rw [eventPoints] at h
    rcases k with _ | k
    · rw [List.getElem?_cons_zero, Option.some.injEq] at h
      exact ⟨o, e, rfl, h.symm⟩
    · rw [List.getElem?_cons_succ] at h
      obtain ⟨o', e', h1, h2⟩ := eventPoints_getElem b c es _ k pt h
      exact ⟨o', e', by rw [List.getElem?_cons_succ]; exact h1, h2⟩

theorem eventPoints_getElem' (b : Nat) (c : Bool) :
    ∀ (E : List Frame.Run.Event) (o : List (List Address)) (k : Nat) (e : Frame.Run.Event),
      E[k]? = some e → ∃ o', (eventPoints b c o E)[k]? = some (eventPoint b c o' e).1
  | [], _, k, e, h => by rw [List.getElem?_nil] at h; cases h
  | x :: es, o, k, e, h => by
    rw [eventPoints]
    rcases k with _ | k
    · rw [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨o, rfl⟩
    · rw [List.getElem?_cons_succ] at h ⊢
      exact eventPoints_getElem' b c es _ k e h

theorem vir_rootPoints (b : Nat) (root : TopLevel.Execution) : VisitsInRoots (rootPoints b root) := by
  intro j pt v hj hv
  unfold rootPoints at hj
  dsimp only at hj
  by_cases hl : j < (eventPoints b (Frame.settlementCommits root.frame root.outcome) []
      (Frame.Run.events root.run)).length
  · rw [List.getElem?_append_left hl] at hj
    obtain ⟨o', e, he, rfl⟩ := eventPoints_getElem _ _ _ _ _ _ hj
    obtain ⟨rfl, hc⟩ := eventPoint_visit _ _ _ _ v hv
    refine ⟨[], [], b, root, by rw [List.nil_append, List.append_nil], Nat.zero_le _, ?_, hc, o', rfl⟩
    rw [List.length_nil, Nat.sub_zero]
    exact he
  · rw [List.getElem?_append_right (by omega)] at hj
    have hm := List.mem_of_getElem? hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl <;> cases hv

theorem vir_topPoints (b : Nat) (run : TopLevel.Result) : VisitsInRoots (topPoints b run) := by
  cases run with
  | refused => exact vir_nil
  | frame f refund result =>
    unfold topPoints
    refine vir_cons_none rfl ?_
    cases f.topLevelExecution? with
    | some r => exact vir_rootPoints b _
    | none => exact vir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl

theorem vir_txPoints (b : Nat) (run : Transaction.Result) : VisitsInRoots (txPoints b run) := by
  unfold txPoints
  dsimp only
  refine vir_cons_none rfl (vir_cons_none rfl ?_)
  refine vir_append (vir_append (vir_append (vir_topPoints b _) ?_) ?_) ?_
  · exact vir_of_none fun pt hpt => by
      rcases List.mem_cons.mp hpt with rfl | hpt
      · rfl
      rcases List.mem_singleton.mp hpt with rfl
      rfl
  · exact vir_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
  · exact vir_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl

theorem vir_opsPoints (b : Nat) :
    ∀ (rs : List Body.OperationResult) (σ : State), VisitsInRoots (opsPoints b σ rs)
  | [], _ => by rw [opsPoints]; exact vir_nil
  | r :: rs, σ => by
    rw [opsPoints]
    refine vir_append ?_ (vir_opsPoints b rs _)
    cases r with
    | systemCall _ _ sr =>
      unfold opPoints sysPoints
      exact vir_cons_none rfl (vir_topPoints b _)
    | requestCall _ _ _ sr =>
      unfold opPoints sysPoints
      exact vir_cons_none rfl (vir_topPoints b _)
    | transaction run => exact vir_txPoints b run
    | withdrawals _ ws =>
      unfold opPoints
      exact vir_of_none fun pt hpt => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hpt; rfl
    | rewards =>
      unfold opPoints
      exact vir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl
    | depositRequests => exact vir_nil
    | buildAccessList => exact vir_nil
    | checkAccessListLimit => exact vir_nil

/-- **Every visit lies in a root's event points** (`PlaceInRootStatement`). -/
theorem place_in_root : PlaceInRootStatement := by
  intro hist j pt v hj hv
  have h : VisitsInRoots hist.points := by
    unfold History.points
    rw [← List.singleton_append]
    refine vir_append (vir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl) ?_
    refine vir_flatMap _ _ fun x _ => ?_
    exact vir_append (vir_opsPoints _ _ _)
      (vir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl)
  obtain ⟨X, Y, b, root, h1, h2, h3, h4, -⟩ := h j pt v hj hv
  exact ⟨X, Y, b, root, h1, h2, h3, h4⟩

/-- A visit's point is its event's point: in particular the frames open at it are the visit's own
frame and the enclosing ones. -/
theorem visit_point (hist : History) (j : Nat) (pt : Point) (v : Frame.Run.Visit)
    (hj : hist.points[j]? = some pt) (hv : pt.visit = some v) :
    pt.openFrames = v.node.start.context :: v.enclosing := by
  have h : VisitsInRoots hist.points := by
    unfold History.points
    rw [← List.singleton_append]
    refine vir_append (vir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl) ?_
    refine vir_flatMap _ _ fun x _ => ?_
    exact vir_append (vir_opsPoints _ _ _)
      (vir_of_none fun pt hpt => by rcases List.mem_singleton.mp hpt with rfl; rfl)
  obtain ⟨-, -, -, -, -, -, -, -, o, rfl⟩ := h j pt v hj hv
  rfl

/-! ## H3 at the places of a history -/

theorem eventPoint_path (b : Nat) (c : Bool) (o : List (List Address)) (e : Frame.Run.Event) :
    (eventPoint b c o e).1.path = some (eventPath e) := by
  cases e with
  | visit w => rfl
  | exit w =>
    unfold eventPoint
    dsimp only
    split <;> rfl

theorem eventPoint_exit_ran (b : Nat) (c : Bool) (o : List (List Address)) (w : Frame.Run.Visit)
    {f : Frame} {cr : Frame.Running} {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (h : w.node.head = .callRan f cr raw pc s) :
    (eventPoint b c o (.exit w)).1.world = s.world ∧ (eventPoint b c o (.exit w)).1.closes = true ∧
      (eventPoint b c o (.exit w)).1.visit = none ∧
      (eventPoint b c o (.exit w)).1.restored = !Frame.settlementCommits f raw ∧
      (eventPoint b c o (.exit w)).1.frame = some w.node.start.context ∧
      (eventPoint b c o (.exit w)).1.path = some w.path ∧
      (eventPoint b c o (.exit w)).1.kept = (w.kept && c) ∧
      (eventPoint b c o (.exit w)).1.rootCommits = c := by
  simp only [eventPoint, h, and_self]

theorem isRanCall_head {n : Frame.Run.Node} (h : IsRanCall n = true) :
    ∃ f cr raw pc s, n.head = .callRan f cr raw pc s := by
  unfold IsRanCall at h
  split at h
  · rename_i f cr raw pc s hh
    exact ⟨f, cr, raw, pc, s, hh⟩
  · cases h

theorem parentNext_callRan {n n' : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {raw : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (h : n.head = .callRan f cr raw pc s) (hn : n.parentNext = some n') : s = n'.start.state := by
  rcases n with ⟨st, ex, run⟩
  cases run with
  | halt _ => cases h
  | next _ _ => cases h
  | callDone _ _ _ _ => cases h
  | callRan _ _ _ _ rest =>
    simp only [Frame.Run.Node.head, Frame.Run.Head.callRan.injEq] at h
    obtain ⟨-, -, -, -, rfl⟩ := h
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
    subst hn
    rfl
  | callDoneEnd _ _ _ => cases h
  | callRanEnd _ _ _ _ => cases h

/-- The frame entered at `q`, located: the places from `q` on are the points of its events. -/
theorem frame_points {hist : History} {q : Nat} {pt₀ : Point} {v : Frame.Run.Visit}
    (hq : hist.points[q]? = some pt₀) (hv : pt₀.visit = some v) (hfs : v.frameStart = true) :
    ∃ (b : Nat) (c : Bool), pt₀.kept = (v.kept && c) ∧ pt₀.rootCommits = c ∧
      ∀ d ev, (Frame.Run.eventsFrom v.node.run v.path v.kept true v.enclosing 0)[d]? = some ev →
        ∃ o, hist.points[q + d]? = some (eventPoint b c o ev).1 := by
  obtain ⟨X, Y, b, root, hsplit, hXle, hE, hc⟩ := place_in_root hist q pt₀ v hq hv
  set E := Frame.Run.events root.run with hEdef
  set c := Frame.settlementCommits root.frame root.outcome
  have hat : ∀ k ev, E[k]? = some ev → ∃ o, hist.points[X.length + k]? = some (eventPoint b c o ev).1 := by
    intro k ev hk
    obtain ⟨o, ho⟩ := eventPoints_getElem' b c E [] k ev hk
    refine ⟨o, ?_⟩
    rw [hsplit, List.append_assoc, Nat.add_comm, getElem?_append_shift]
    unfold rootPoints
    dsimp only
    rw [List.append_assoc, List.getElem?_append_left (List.getElem?_eq_some_iff.mp ho).1]
    exact ho
  set i := q - X.length
  have hqi : q = X.length + i := by omega
  obtain ⟨o₀, h₀⟩ := hat i _ hE
  rw [← hqi, hq, Option.some.injEq] at h₀
  have hi : i < E.length := (List.getElem?_eq_some_iff.mp hE).1
  have hEi : E[i] = Frame.Run.Event.visit v := (List.getElem?_eq_some_iff.mp hE).2
  have hEsplit : E = E.take i ++ Frame.Run.Event.visit v :: E.drop (i + 1) := by
    rw [← hEi, ← List.drop_eq_getElem_cons hi, List.take_append_drop]
  obtain ⟨inside, after, hpost, hF, -, -⟩ :=
    subtree_contiguous root.running root.outcome root.run _ _ v hEsplit hfs
  refine ⟨b, c, by rw [h₀]; rfl, by rw [h₀]; rfl, fun d ev hd => ?_⟩
  have hEd : E[i + d]? = some ev := by
    have hE2 : E = E.take i ++ (Frame.Run.Event.visit v :: inside) ++ after := by
      rw [List.append_assoc, List.cons_append, ← hpost]
      exact hEsplit
    rw [← hF] at hE2
    rw [hE2, List.append_assoc, show i + d = d + (E.take i).length by
      rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]; omega, getElem?_append_shift,
      List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).1]
    exact hd
  obtain ⟨o, ho⟩ := hat _ _ hEd
  exact ⟨o, by rw [hqi, Nat.add_assoc]; exact ho⟩

/-- **H3, the bridge at the places of a history** (`SpineBridgeStatement`). -/
theorem spine_bridge : SpineBridgeStatement := by
  intro hist q pt₀ v hq hv hfs
  obtain ⟨b, c, hk₀, hc₀, hat⟩ := frame_points hq hv hfs
  obtain ⟨-, hlen, hctx, hnext, hvis, hsucc⟩ :=
    spine_in_events v.node.start v.node.exit v.node.run v.path v.kept true v.enclosing 0
  refine ⟨hlen, ?_, ?_⟩
  · intro m n d hn hd
    obtain ⟨o, ho⟩ := hat d _ (hvis m n d hn hd)
    refine ⟨_, ho, rfl, rfl, ?_, rfl, ?_, ?_, rfl, rfl⟩
    · show some n.start.context = _
      rw [hctx n (List.mem_of_getElem? hn)]
    · show (v.kept && c) = _
      rw [hk₀]
    · show c = _
      rw [hc₀]
  · intro m n n' d d' hn hn' hd hd'
    obtain ⟨h1, h2⟩ := hsucc m n d d' hn hd hd'
    refine ⟨h1, fun hr => ?_⟩
    obtain ⟨hlt, hex, hbet⟩ := h2 hr
    obtain ⟨f, cr, raw, pc, s, hh⟩ := isRanCall_head hr
    refine ⟨hlt, ?_, ?_⟩
    · obtain ⟨o, ho⟩ := hat _ _ hex
      have hs : s = n'.start.state := parentNext_callRan hh (hnext m n n' hn hn')
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := eventPoint_exit_ran b c o (spineVisit n v.path v.kept true v.enclosing m) hh
      refine ⟨_, by rw [show q + d' - 1 = q + (d' - 1) by omega]; exact ho, e2, e3, ?_, ?_, e6, ?_, ?_, ?_⟩
      · rw [e1, hs]
      · rw [e5]
        show some n.start.context = _
        rw [hctx n (List.mem_of_getElem? hn)]
      · rw [e7, hk₀]; rfl
      · rw [e8, hc₀]
      · intro f' cr' raw' pc' s' hh'
        rw [hh] at hh'
        simp only [Frame.Run.Head.callRan.injEq] at hh'
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hh'
        exact ⟨e4, hs⟩
    · intro e he1 he2
      obtain ⟨ev, hev, hl, hp⟩ := hbet (e - q) (by omega) (by omega)
      obtain ⟨o, ho⟩ := hat _ _ hev
      refine ⟨_, eventPath ev, by rw [show e = q + (e - q) by omega]; exact ho, eventPoint_path b c o ev, hl, hp⟩

/-! ## H3, the design's form -/

/-- What a point contributes to `spanPre m`. -/
def visitHash (m : Address) (pt : Point) : Option Bytes :=
  match pt.visit with
  | some v => if RunsAs m v.node.start.context = true then hashedAt? v else none
  | none => none

/-- A range of a list's indexed elements, filtered and mapped. -/
theorem filter_range_list {α β : Type} (g : α → Option β) (L : List α) (a b : Nat) (hab : a ≤ b)
    (hb : b < L.length) :
    ((L.zipIdx).filter (fun x => decide (a ≤ x.2 ∧ x.2 ≤ b))).filterMap (fun x => g x.1) =
      ((L.drop a).take (b + 1 - a)).filterMap g := by
  have hL : L = L.take a ++ ((L.drop a).take (b + 1 - a) ++ (L.drop a).drop (b + 1 - a)) := by
    rw [List.take_append_drop, List.take_append_drop]
  have hlA : (L.take a).length = a := by
    rw [List.length_take]; omega
  have hlM : ((L.drop a).take (b + 1 - a)).length = b + 1 - a := by
    rw [List.length_take, List.length_drop]; omega
  set P : α × Nat → Bool := fun x => decide (a ≤ x.2 ∧ x.2 ≤ b)
  have h1 : List.filter P ((L.take a).zipIdx) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    rintro ⟨pt, j⟩ hx
    have := List.mem_zipIdx hx
    rw [hlA] at this
    simp only [P, decide_eq_true_eq, not_and, Nat.not_le]
    omega
  have h2 : List.filter P (((L.drop a).take (b + 1 - a)).zipIdx (0 + (L.take a).length)) =
      ((L.drop a).take (b + 1 - a)).zipIdx (0 + (L.take a).length) := by
    refine List.filter_eq_self.mpr ?_
    rintro ⟨pt, j⟩ hx
    have h1' := (List.mem_zipIdx hx).1
    have h2' := (List.mem_zipIdx hx).2.1
    rw [hlA] at h1' h2'
    rw [hlM] at h2' 
    simp only [P, decide_eq_true_eq]
    omega
  have h3 : List.filter P (((L.drop a).drop (b + 1 - a)).zipIdx
      (0 + (L.take a).length + ((L.drop a).take (b + 1 - a)).length)) = [] := by
    refine List.filter_eq_nil_iff.mpr ?_
    rintro ⟨pt, j⟩ hx
    have h1' := (List.mem_zipIdx hx).1
    rw [hlA, hlM] at h1'
    simp only [P, decide_eq_true_eq, not_and, Nat.not_le]
    omega
  conv_lhs => rw [hL]
  rw [List.zipIdx_append, List.zipIdx_append, List.filter_append, List.filter_append, h1, h2, h3,
    List.nil_append, List.append_nil,
    show (List.filterMap (fun (x : α × Nat) => g x.1)) = List.filterMap (g ∘ Prod.fst) from rfl,
    ← List.filterMap_map, List.zipIdx_map_fst]

/-- `spanPre` over a range is the contributions of the points in that range. -/
theorem spanPre_range (m : Address) (hist : History) (a b : hist.Place) (hab : a.val ≤ b.val) :
    spanPre m hist a b = ((hist.points.drop a.val).take (b.val + 1 - a.val)).filterMap (visitHash m) :=
  filter_range_list (visitHash m) hist.points a.val b.val hab b.isLt

theorem isRanCall_isCallNode {n : Frame.Run.Node} (h : IsRanCall n = true) :
    IsCallNode n = true ∧ IsDoneCall n = false := by
  obtain ⟨f, cr, raw, pc, s, hh⟩ := isRanCall_head h
  unfold IsCallNode IsDoneCall
  rw [hh]
  exact ⟨rfl, rfl⟩

theorem pt_of_getElem? {hist : History} {j : Nat} {pt : Point} (h : hist.points[j]? = some pt)
    (hj : j < hist.points.length) : hist.pt ⟨j, hj⟩ = pt := by
  unfold History.pt
  rw [List.get_eq_getElem]
  exact (List.getElem?_eq_some_iff.mp h).2

theorem getElem?_pt (hist : History) (q : hist.Place) : hist.points[q.val]? = some (hist.pt q) := by
  unfold History.pt
  rw [List.get_eq_getElem]
  exact List.getElem?_eq_getElem q.isLt

/-- The contributions of a stretch of a frame's spine visits to `spanPre`. -/
theorem visits_hash {hist : History} {q d i k : Nat} {sp : List Frame.Run.Node} {ctx : CallContext}
    (m : Address) (hctx : ∀ n ∈ sp, n.start.context = ctx)
    (hat : ∀ j, j ≤ k - i → ∃ n pt, sp[i + j]? = some n ∧ hist.points[q + d + j]? = some pt ∧
      pt.visit.map Frame.Run.Visit.node = some n) (hik : i ≤ k) :
    ((hist.points.drop (q + d)).take (k - i + 1)).filterMap (visitHash m) =
      if RunsAs m ctx = true then segPre sp i k else [] := by
  set vh : Option Frame.Run.Node → Option Bytes :=
    fun o => o.bind fun n => if RunsAs m n.start.context = true then hashedAt? (bare n) else none
  have hvh : visitHash m = vh ∘ fun pt => pt.visit.map Frame.Run.Visit.node := by
    funext pt
    unfold visitHash
    show _ = vh (pt.visit.map Frame.Run.Visit.node)
    cases pt.visit <;> rfl
  have hmap : ((hist.points.drop (q + d)).take (k - i + 1)).map (fun pt => pt.visit.map Frame.Run.Visit.node) =
      ((sp.drop i).take (k + 1 - i)).map some := by
    refine List.ext_getElem? fun j => ?_
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_take, List.getElem?_take, List.getElem?_drop,
      List.getElem?_drop]
    by_cases hj : j < k - i + 1
    · rw [ite_eq_left hj, ite_eq_left (by omega)]
      obtain ⟨n, pt, hn, hpt, hv⟩ := hat j (by omega)
      rw [show q + d + j = q + d + j from rfl] at hpt
      rw [hpt, hn, Option.map_some, Option.map_some, hv]
    · rw [ite_eq_right hj, ite_eq_right (by omega)]
      rfl
  rw [hvh, ← List.filterMap_map, hmap, List.filterMap_map]
  have hsub : ∀ n ∈ (sp.drop i).take (k + 1 - i), n.start.context = ctx :=
    fun n hn => hctx n (List.mem_of_mem_drop (List.mem_of_mem_take hn))
  unfold segPre
  split
  · rename_i hr
    refine List.filterMap_congr rfl fun n hn => ?_
    show (if RunsAs m n.start.context = true then hashedAt? (bare n) else none) = _
    rw [hsub n hn, ite_eq_left hr]
  · rename_i hr
    refine List.filterMap_eq_nil_iff.mpr fun n hn => ?_
    show (if RunsAs m n.start.context = true then hashedAt? (bare n) else none) = none
    rw [hsub n hn, ite_eq_right hr]

/-- **H3, the design's form** (`SegmentBridgeStatement`). -/
theorem segment_bridge : SegmentBridgeStatement := by
  intro hist q v hv hfs sp P i k _hst hend
  obtain ⟨hlen, hvis, hsucc⟩ := spine_bridge hist q.val (hist.pt q) v (getElem?_pt hist q) hv hfs
  obtain ⟨hik, ⟨nk, hnk, -, -⟩, hmid⟩ := hend
  have hctx := spine_context v.node.run
  have hk : k < sp.length := (List.getElem?_eq_some_iff.mp hnk).1
  have hnode : ∀ j, j ≤ k → ∃ n, sp[j]? = some n := fun j hj =>
    ⟨sp[j], List.getElem?_eq_getElem (by omega)⟩
  have hpos : ∀ j, j ≤ k → ∃ d, P[j]? = some d := fun j hj =>
    ⟨P[j]'(by rw [hlen]; exact (by omega : j < sp.length)), List.getElem?_eq_getElem _⟩
  have hnr : ∀ m n, i ≤ m → m < k → sp[m]? = some n → IsRanCall n = false := by
    intro m n h1 h2 hn
    cases hr : IsRanCall n
    · rfl
    · exfalso
      obtain ⟨hc, hd⟩ := isRanCall_isCallNode hr
      rcases hmid m n h1 h2 hn with h | ⟨-, h⟩
      · rw [hc, Bool.true_or] at h; cases h
      · rw [hd] at h; cases h
  obtain ⟨ni, hni⟩ := hnode i hik
  obtain ⟨d, hd⟩ := hpos i hik
  have hcons : ∀ j, j ≤ k - i → P[i + j]? = some (d + j) := by
    intro j
    induction j with
    | zero => intro _; exact hd
    | succ j ih =>
      intro hj
      obtain ⟨n, hn⟩ := hnode (i + j) (by omega)
      obtain ⟨n', hn'⟩ := hnode (i + j + 1) (by omega)
      obtain ⟨d', hd'⟩ := hpos (i + j + 1) (by omega)
      have := (hsucc (i + j) n n' (d + j) d' hn hn' (ih (by omega)) hd').1 (hnr _ n (by omega) (by omega) hn)
      rw [← Nat.add_assoc, hd', this, Nat.add_assoc]
  have hvisit : ∀ j, j ≤ k - i → ∃ n pt, sp[i + j]? = some n ∧ hist.points[q.val + d + j]? = some pt ∧
      pt.visit = some (spineVisit n v.path v.kept true v.enclosing (i + j)) ∧ pt.world = n.start.state.world := by
    intro j hj
    obtain ⟨n, hn⟩ := hnode (i + j) (by omega)
    obtain ⟨pt, hpt, hv', hw, -⟩ := hvis (i + j) n (d + j) hn (hcons j hj)
    exact ⟨n, pt, hn, by rw [Nat.add_assoc]; exact hpt, hv', hw⟩
  obtain ⟨nb, ptb, hnb, hptb, -, hwb⟩ := hvisit (k - i) (Nat.le_refl _)
  have hbl : q.val + d + (k - i) < hist.points.length := (List.getElem?_eq_some_iff.mp hptb).1
  rw [Nat.add_sub_cancel' hik] at hnb
  have hPk : P[k]? = some (d + (k - i)) := by
    have := hcons (k - i) (Nat.le_refl _); rwa [Nat.add_sub_cancel' hik] at this
  have hworld_b : hist.world ⟨_, hbl⟩ = nodeWorld sp k := by
    unfold History.world nodeWorld
    rw [pt_of_getElem? hptb hbl, hnb, hwb]
    rfl
  have hspan : ∀ (a : hist.Place) (m : Address), (a.val = q.val + d ∨ (a.val + 1 = q.val + d ∧ (hist.pt a).visit = none)) →
      spanPre m hist a ⟨_, hbl⟩ = if RunsAs m v.node.start.context = true then segPre sp i k else [] := by
    intro a m ha
    have hW := visits_hash (hist := hist) (q := q.val) (d := d) (i := i) (k := k) m hctx
      (fun j hj => by
        obtain ⟨n, pt, hn, hpt, hv', -⟩ := hvisit j hj
        exact ⟨n, pt, hn, hpt, by rw [hv']; rfl⟩) hik
    rcases ha with ha | ⟨ha, hnone⟩
    · rw [spanPre_range m hist a ⟨_, hbl⟩ (by show a.val ≤ q.val + d + (k - i); omega)]
      dsimp only
      rw [ha, show q.val + d + (k - i) + 1 - (q.val + d) = k - i + 1 by omega]
      exact hW
    · rw [spanPre_range m hist a ⟨_, hbl⟩ (by show a.val ≤ q.val + d + (k - i); omega)]
      dsimp only
      rw [List.drop_eq_getElem_cons a.isLt, show q.val + d + (k - i) + 1 - a.val = (k - i + 1) + 1 by omega,
        List.take_succ_cons, List.filterMap_cons]
      have : visitHash m hist.points[a.val] = none := by
        unfold visitHash
        rw [show hist.points[a.val] = hist.pt a by unfold History.pt; rw [List.get_eq_getElem], hnone]
      rw [this, show a.val + 1 = q.val + d from ha]
      exact hW
  by_cases hret : 0 < i ∧ (sp[i - 1]?.map IsRanCall) = some true
  · obtain ⟨hi0, hmap⟩ := hret
    obtain ⟨n0, hn0, hr0⟩ := Option.map_eq_some_iff.mp hmap
    obtain ⟨d0, hd0⟩ := hpos (i - 1) (by omega)
    have hii : i - 1 + 1 = i := by omega
    have hs := hsucc (i - 1) n0 ni d0 d hn0 (by rw [hii]; exact hni) hd0 (by rw [hii]; exact hd)
    obtain ⟨hlt, ⟨pta, hpta, hcl, hvn, hwa, -, -, -, -, -⟩, -⟩ := hs.2 hr0
    have hal : q.val + d - 1 < hist.points.length := (List.getElem?_eq_some_iff.mp hpta).1
    have hpa := pt_of_getElem? hpta hal
    refine ⟨⟨_, hal⟩, ⟨_, hbl⟩, d, hd, hPk, ?_, rfl, ?_, ?_, hworld_b, ?_, ?_, ?_⟩
    · show q.val + d - 1 = q.val + segStartOff sp P i
      unfold segStartOff
      rw [ite_eq_left ⟨hi0, hmap⟩, hd, Option.getD_some]
      omega
    · show q.val + d - 1 ≤ q.val + d + (k - i)
      omega
    · unfold History.world nodeWorld
      rw [hpa, hwa, hni]
      rfl
    · intro j n h1 h2 hn
      obtain ⟨n', pt, hn', hpt, hv', hw⟩ := hvisit (j - i) (by omega)
      rw [Nat.add_sub_cancel' h1] at hn' hv'
      rw [hn'] at hn
      cases hn
      exact ⟨pt, hpt, hv', hw⟩
    · intro _
      refine ⟨by rw [hpa]; exact hcl, by rw [hpa]; exact hvn, n0, hn0, hr0, ?_⟩
      unfold startSpawn
      rw [ite_eq_left hi0, hn0]
      dsimp only
      rw [ite_eq_left hr0]
    · intro m
      exact hspan ⟨_, hal⟩ m (.inr ⟨by show q.val + d - 1 + 1 = _; omega, by rw [hpa]; exact hvn⟩)
  · obtain ⟨n, pt, hn, hpt, -, hw⟩ := hvisit 0 (Nat.zero_le _)
    have hal : q.val + d + 0 < hist.points.length := (List.getElem?_eq_some_iff.mp hpt).1
    rw [Nat.add_zero] at hn
    refine ⟨⟨_, hal⟩, ⟨_, hbl⟩, d, hd, hPk, ?_, rfl, ?_, ?_, hworld_b, ?_, ?_, ?_⟩
    · show q.val + d + 0 = q.val + segStartOff sp P i
      unfold segStartOff
      rw [ite_eq_right hret, hd, Option.getD_some, Nat.add_zero]
    · show q.val + d + 0 ≤ q.val + d + (k - i)
      omega
    · unfold History.world nodeWorld
      rw [pt_of_getElem? hpt hal, hn, hw]
      rfl
    · intro j n h1 h2 hn
      obtain ⟨n', pt, hn', hpt, hv', hw⟩ := hvisit (j - i) (by omega)
      rw [Nat.add_sub_cancel' h1] at hn' hv'
      rw [hn'] at hn
      cases hn
      exact ⟨pt, hpt, hv', hw⟩
    · intro h
      exact absurd h (by show ¬ (q.val + d + 0 < q.val + d); omega)
    · intro m
      exact hspan ⟨_, hal⟩ m (.inl (by show q.val + d + 0 = _; omega))

end Blanc.Chain
