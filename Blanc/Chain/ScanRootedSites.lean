import Blanc.Chain.ScanFramesFacts

/-!
# Scan entries after a rooted place, and which entries carry an allowance

Goal `blanc-uniswap-line-v1`, unit F6 (`v4_rule_book_execution`). Contract-neutral: any holder
`m`, token address, balance reader and start.

* **Sites after the root** (`scan_rooted_sites`): when the contract at `a` is rooted at `p`, every
  entry of the scan's stack at a place `j ≥ p` that is sited in a frame running as `a` was opened
  after `p`. An arrival keeps entries of the stack before it or opens one at its own position
  (`fstep_mem`), and at `p` itself no entry runs as `a` (`scan_quiet`).
* **Allowances fit** (`innermostAllow_of_mem`): an entry carries an allowance exactly when it is
  a transfer by `m` sited at or after the start, and each entry's snapshot records which entries
  below it carry one (`AllowsFit`). Charges keep an allowance present, restorations put back a
  snapshot with the same pattern, and dropped entries leave a suffix. So whenever such a transfer
  is open, the innermost open allowance exists.
-/

namespace Blanc.Chain

open Jaune

/-! ## Sites after the root -/

/-- An entry the shape scan holds at `j ≥ p` was held at `p` or opened after it. -/
theorem shape_stack_since (L : List Point) (p : Nat) :
    ∀ j, p ≤ j → j < L.length → ∀ e ∈ ((L.take (j + 1)).foldl fstep FScan.init).stack,
      e ∈ ((L.take (p + 1)).foldl fstep FScan.init).stack ∨ p < e.site
  | j, hpj, hj, e, he => by
    rcases Nat.eq_or_lt_of_le hpj with rfl | hlt
    · exact .inl he
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hpos := (prov L (i + 1) (by omega)).1
      rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append,
        List.foldl_cons, List.foldl_nil] at he
      rcases fstep_mem (List.mem_append_left _ he) with hold | ⟨hsite, -⟩
      · exact shape_stack_since L p i (by omega) (by omega) e hold
      · rw [hpos] at hsite
        exact .inr (by omega)

/-- The scan's stack shape at a place is the shape scan's. -/
theorem scanAt_shape (m tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat) :
    (scanAt m tok bal start pts j).shape = (pts.take (j + 1)).foldl fstep FScan.init :=
  (foldl_shape m tok bal start (pts.take (j + 1)) {} trivial).1

/-- **Entries of the rooted contract open after its root.** At a place `j ≥ p`, every entry of
the scan's stack sited in a frame running as the contract rooted at `p` was opened after `p`. -/
theorem scan_rooted_sites {a : Address} {code : ByteArray} {store : Nat → Nat → Prop} {hist : History}
    {p j : hist.Place} (rooted : Rooted a code store hist p) (hpj : p ≤ j)
    (m tok : Address) (bal : World → Nat) (start : Nat) :
    ∀ e ∈ (scanAt m tok bal start hist.points j.val).stack, RunsAs a e.siteCtx = true → p.val < e.site := by
  intro e he hrun
  have hshape : e.shape ∈ (scanAt m tok bal start hist.points j.val).shape.stack :=
    List.mem_map_of_mem he
  rw [scanAt_shape] at hshape
  rcases shape_stack_since hist.points p.val j.val hpj j.isLt e.shape hshape with hold | hlt
  · rw [← scanAt_shape m tok bal start] at hold
    obtain ⟨e', he', heq⟩ := List.mem_map.mp hold
    have hctx : e'.siteCtx = e.siteCtx := congrArg Shape.ctx heq
    have quiet := scan_quiet a code store hist p rooted m tok bal start e' (List.mem_append_left _ he')
    rw [hctx, hrun] at quiet
    cases quiet
  · exact hlt

/-! ## Allowances fit the transfers -/

/-- Whether an entry is a transfer by `m` of `tok` sited at or after `start`. -/
def Open.isTransferSince (m tok : Address) (start : Nat) (e : Open) : Bool :=
  decide (start ≤ e.site) && (transferAmount? m tok e.siteCtx e.sp).isSome

/-- Which entries of a stack carry an allowance. -/
def allowPattern (st : List Open) : List Bool := st.map fun e => e.allow.isSome

/-- **The allowances fit**: each entry carries an allowance exactly when it is a transfer since
the start, and its snapshot records the pattern of the entries below it. -/
def AllowsFit (m tok : Address) (start : Nat) : List Open → Prop
  | [] => True
  | x :: B => x.allow.isSome = x.isTransferSince m tok start ∧
      x.snapshot.map Option.isSome = allowPattern B ∧ AllowsFit m tok start B

theorem AllowsFit.tail {m tok : Address} {start : Nat} {x : Open} {B : List Open}
    (h : AllowsFit m tok start (x :: B)) : AllowsFit m tok start B := h.2.2

theorem AllowsFit.dropWhile {m tok : Address} {start : Nat} (q : Open → Bool) :
    ∀ {st : List Open}, AllowsFit m tok start st → AllowsFit m tok start (st.dropWhile q)
  | [], h => h
  | x :: B, h => by
    rw [List.dropWhile_cons]
    split
    · exact AllowsFit.dropWhile q h.tail
    · exact h

theorem charge_fit {m tok : Address} {start : Nat} (f : Nat) :
    ∀ {st : List Open}, AllowsFit m tok start st →
      AllowsFit m tok start (charge f st) ∧ allowPattern (charge f st) = allowPattern st
  | [], h => ⟨h, rfl⟩
  | x :: B, h => by
    unfold charge
    rcases hx : x.allow with _ | a
    · obtain ⟨h1, h2⟩ := charge_fit f h.tail
      refine ⟨⟨h.1, h.2.1.trans h2.symm, h1⟩, ?_⟩
      show x.allow.isSome :: allowPattern (charge f B) = x.allow.isSome :: allowPattern B
      rw [h2]
    · refine ⟨⟨?_, h.2.1, h.2.2⟩, ?_⟩
      · change true = x.isTransferSince m tok start
        rw [← h.1, hx]
        rfl
      · show (some (a - f)).isSome :: allowPattern B = x.allow.isSome :: allowPattern B
        rw [hx]
        rfl

theorem restore_fit {m tok : Address} {start : Nat} :
    ∀ {es : List Open} {snap : List (Option Nat)}, snap.map Option.isSome = allowPattern es →
      AllowsFit m tok start es →
      AllowsFit m tok start (restoreAllows snap es) ∧ allowPattern (restoreAllows snap es) = allowPattern es
  | [], _, _, h => by
    unfold restoreAllows
    rw [List.zipWith_nil_left]
    exact ⟨h, rfl⟩
  | x :: B, [], hs, _ => by cases hs
  | x :: B, a :: as, hs, h => by
    have hs' := List.cons.inj hs
    obtain ⟨h1, h2⟩ := restore_fit hs'.2 h.tail
    have hrest : restoreAllows (a :: as) (x :: B) = { x with allow := a } :: restoreAllows as B := rfl
    rw [hrest]
    refine ⟨⟨?_, h.2.1.trans h2.symm, h1⟩, ?_⟩
    · exact hs'.1.trans h.1
    · show a.isSome :: allowPattern (restoreAllows as B) = x.allow.isSome :: allowPattern B
      rw [hs'.1, h2]

theorem chargedStack_fit {m tok : Address} {start : Nat} (bal : World → Nat) (s : Scan) (pt : Point)
    (h : AllowsFit m tok start s.stack) : AllowsFit m tok start (chargedStack bal start s pt) := by
  unfold chargedStack
  rcases s.prev with _ | w
  · exact h
  · dsimp only
    split
    · exact (charge_fit _ h).1
    · exact h

theorem allows_pattern (st : List Open) : (allows st).map Option.isSome = allowPattern st := by
  unfold allows allowPattern
  rw [List.map_map]
  rfl

/-- **An arrival keeps the allowances fitting.** -/
theorem arrive_fit (m tok : Address) (bal : World → Nat) (start : Nat) (s : Scan) (pt : Point)
    (h : AllowsFit m tok start s.stack) : AllowsFit m tok start (arrive m tok bal start s pt).stack := by
  rw [arrive_eq]
  have h1 := chargedStack_fit (m := m) (tok := tok) bal s pt h
  generalize chargedStack bal start s pt = st1 at h1
  have h2 := AllowsFit.dropWhile (fun x : Open => x.sp.atEntry) h1
  unfold arriveFrom
  generalize st1.dropWhile (fun x : Open => x.sp.atEntry) = st2 at h2 ⊢
  have push : ∀ st3 : List Open, AllowsFit m tok start st3 →
      AllowsFit m tok start (match pt.visit with
        | some v =>
          match spawnOf v with
          | some sp =>
            { site := s.pos, siteCtx := v.node.start.context, sp,
              allow := if start ≤ s.pos then transferAmount? m tok v.node.start.context sp else none,
              snapshot := allows st3 } :: st3
          | none => st3
        | none => st3) := by
    intro st3 h3
    rcases pt.visit with _ | v
    · exact h3
    · dsimp only
      rcases spawnOf v with _ | sp
      · exact h3
      · refine ⟨?_, allows_pattern _, h3⟩
        unfold Open.isTransferSince
        dsimp only
        by_cases hle : start ≤ s.pos
        · rw [ite_eq_left_iff.mpr (fun h => absurd hle h), decide_eq_true hle, Bool.true_and]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hle), decide_eq_false hle, Bool.false_and]
          rfl
  cases hc : pt.closes
  · exact push _ h2
  · rcases st2 with _ | ⟨e, es⟩
    · exact push _ trivial
    · cases hr : pt.restored
      · exact push _ h2.tail
      · exact push _ (restore_fit h2.2.1 h2.tail).1

theorem foldl_fit (m tok : Address) (bal : World → Nat) (start : Nat) :
    ∀ (L : List Point) (s : Scan), AllowsFit m tok start s.stack →
      AllowsFit m tok start (L.foldl (arrive m tok bal start) s).stack
  | [], _, h => h
  | pt :: L, s, h => foldl_fit m tok bal start L _ (arrive_fit m tok bal start s pt h)

/-- **The scan's allowances fit**, before every position. -/
theorem scanBefore_fit (m tok : Address) (bal : World → Nat) (start : Nat) (pts : List Point) (j : Nat) :
    AllowsFit m tok start (scanBefore m tok bal start pts j).stack :=
  foldl_fit m tok bal start _ {} trivial

/-- The innermost open allowance exists when some entry carries one. -/
theorem innermostAllow_isSome {st : List Open} {e : Open} (he : e ∈ st) (hs : e.allow.isSome = true) :
    ∃ a, innermostAllow st = some a := by
  induction st with
  | nil => cases he
  | cons x B ih =>
    unfold innermostAllow
    rcases hx : x.allow with _ | a
    · rcases List.mem_cons.mp he with rfl | he
      · rw [hx] at hs
        cases hs
      · exact ih he
    · exact ⟨a, rfl⟩

/-- **An open transfer since the start has an innermost allowance.** -/
theorem innermostAllow_of_mem {m tok : Address} {start : Nat} {st : List Open} {e : Open}
    (fit : AllowsFit m tok start st) (he : e ∈ st) (hsite : start ≤ e.site)
    (htr : (transferAmount? m tok e.siteCtx e.sp).isSome = true) : ∃ a, innermostAllow st = some a := by
  have hfit : e.allow.isSome = e.isTransferSince m tok start := by
    induction st with
    | nil => cases he
    | cons x B ih =>
      rcases List.mem_cons.mp he with rfl | he
      · exact fit.1
      · exact ih fit.tail he
  apply innermostAllow_isSome he
  rw [hfit]
  unfold Open.isTransferSince
  rw [decide_eq_true hsite, Bool.true_and, htr]

end Blanc.Chain
