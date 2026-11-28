import Blanc.Chain.PointPairs
import Blanc.Chain.WordsHistorySettlement

/-! Which consecutive points transfer storage unchanged, and how operation traces join. -/

namespace Blanc.Chain

open Jaune

/-- The persistent words are kept. The transient words either agree or reset at a boundary
between two plain points. -/
def OuterWordsMove (a : Address) (p q : Point) : Prop :=
  StorageUnchanged a p.world.state q.world.state ∧
    (q.world.transientStorage.getD a Storage.empty = p.world.transientStorage.getD a Storage.empty ∨
      Plain p ∧ Plain q ∧ q.world.transientStorage = .empty)

theorem OuterWordsMove.of_kept {a : Address} {p q : Point} (h : AccountKept a p.world q.world) :
    OuterWordsMove a p q := ⟨h.storage, .inl h.transient⟩

/-- The only possible instruction-specific premise at an outer edge: the protected address
does not execute `SELFDESTRUCT` at its terminal visit. -/
def SafeTerminal (a : Address) (p : Point) : Prop :=
  ∀ v, p.visit = some v → v.node.start.context.recipient = a →
    v.node.start.getOp ≠ some (.halt .selfdestruct)

/-- Outer edges end at a non-closing marker or start from a plain point. Nested entry,
continuation, and return belong to the frame adjacency cases. -/
def OuterEdge (p q : Point) : Prop :=
  q.visit = none ∧ q.closes = false ∨ Plain p

/-- The code at both actual points distinguishes ordinary fee and erasure steps from
modifications of the protected account itself. -/
def OuterPair (a : Address) (code : ByteArray) (p q : Point) : Prop :=
  p.kept = true → q.restored = false → p.world.state.getCode a = code →
    q.world.state.getCode a = code → SafeTerminal a p →
    OuterEdge p q → OuterWordsMove a p q

/-- An edge assertion at every actual adjacent index of the trace. -/
def OuterPairs (a : Address) (code : ByteArray) (pts : List Point) : Prop :=
  ∀ i p q, pts[i]? = some p → pts[i + 1]? = some q → OuterPair a code p q

theorem outerPairs_nil {a : Address} {code : ByteArray} : OuterPairs a code [] :=
  fun _ _ _ h => (nomatch h)

theorem outerPairs_single {a : Address} {code : ByteArray} (p : Point) :
    OuterPairs a code [p] := by
  intro i p q _ hq
  rw [List.getElem?_cons_succ, List.getElem?_nil] at hq
  cases hq

/-- Consecutive indices in an append lie in one side or straddle its last and first point. -/
theorem outerPairs_append {a : Address} {code : ByteArray} {xs ys : List Point}
    (hx : OuterPairs a code xs) (hy : OuterPairs a code ys)
    (seam : ∀ p q, xs.getLast? = some p → ys.head? = some q → OuterPair a code p q) :
    OuterPairs a code (xs ++ ys) := by
  intro i p q hp hq
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at hp
    by_cases hi' : i + 1 < xs.length
    · rw [List.getElem?_append_left hi'] at hq
      exact hx i p q hp hq
    · have hxlen : xs.length = i + 1 := by omega
      have hil : xs.length - 1 = i := by omega
      have hir : i + 1 - xs.length = 0 := by omega
      have hpl : xs.getLast? = some p := by
        rw [List.getLast?_eq_getElem?, hil]
        exact hp
      have hqr : ys.head? = some q := by
        rw [List.getElem?_append_right (Nat.le_of_not_lt hi'), hir] at hq
        rw [List.head?_eq_getElem?]
        exact hq
      exact seam p q hpl hqr
  · rw [List.getElem?_append_right (by omega)] at hp hq
    exact hy (i - xs.length) p q hp (by rwa [show i - xs.length + 1 = i + 1 - xs.length by omega])

/-- A complete operation trace starts from an empty transient world and ends in a plain marker
whose persistent state is exactly the accepted output. Invisible operations leave the state
unchanged. -/
structure OuterTrace (a : Address) (code : ByteArray) (before after : State) (pts : List Point) : Prop where
  pairs : OuterPairs a code pts
  first : ∀ p, pts.head? = some p → Plain p ∧ p.world.transientStorage = .empty ∧
    (before.getCode a = code → StorageUnchanged a before p.world.state)
  last : ∀ p, pts.getLast? = some p → Plain p ∧ p.world.state = after
  empty : pts = [] → after = before

theorem OuterTrace.nil (a : Address) (code : ByteArray) (s : State) : OuterTrace a code s s [] :=
  ⟨outerPairs_nil, fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ => rfl⟩

theorem OuterTrace.append {a : Address} {code : ByteArray} {pre mid post : State} {xs ys : List Point}
    (hx : OuterTrace a code pre mid xs) (hy : OuterTrace a code mid post ys) :
    OuterTrace a code pre post (xs ++ ys) where
  pairs := outerPairs_append hx.pairs hy.pairs fun p q hp hq hpk hqr hc _ _ _ => by
    obtain ⟨hplain, hmid⟩ := hx.last p hp
    obtain ⟨hplain', hempty, hstorage⟩ := hy.first q hq
    have hcode : mid.getCode a = code := hmid ▸ hc
    exact ⟨by rw [hmid]; exact hstorage hcode, .inr ⟨hplain, hplain', hempty⟩⟩
  first p hp := by
    cases hxs : xs with
    | nil =>
      rw [hxs, List.nil_append] at hp
      rw [← hx.empty hxs]
      exact hy.first p hp
    | cons head tail =>
      have hfirst : xs.head? = some p := by
        rw [hxs, List.cons_append, List.head?_cons] at hp
        rw [hxs, List.head?_cons]
        exact hp
      exact hx.first p hfirst
  last p hp := by
    rw [List.getLast?_append] at hp
    cases hys : ys with
    | nil =>
      rw [hys, List.getLast?_nil, Option.none_or] at hp
      rw [hy.empty hys]
      exact hx.last p hp
    | cons head tail =>
      have hn : ys.getLast? ≠ none := by
        intro h
        have he := List.getLast?_eq_none_iff.mp h
        rw [hys] at he
        cases he
      cases hlast : ys.getLast? with
      | none => exact False.elim (hn hlast)
      | some last =>
        rw [hlast, Option.some_or] at hp
        exact hy.last p (hlast.trans hp)
  empty h := by
    obtain ⟨hxs, hys⟩ := List.append_eq_nil_iff.mp h
    exact (hy.empty hys).trans (hx.empty hxs)

theorem plain_settlementPoint (b : Nat) (s : State) (d : List Address) :
    Plain (settlementPoint b s d) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A plain marker following an already completed state. -/
theorem OuterTrace.marker {a : Address} {code : ByteArray} {s t : State} {pt : Point}
    (hplain : Plain pt) (ht : pt.world.state = t) (he : pt.world.transientStorage = .empty)
    (hs : s.getCode a = code → StorageUnchanged a s t) :
    OuterTrace a code s t [pt] where
  pairs := outerPairs_single _
  first p h := by
    cases h
    exact ⟨hplain, he, fun hc => ht ▸ hs hc⟩
  last p h := by cases h; exact ⟨hplain, ht⟩
  empty h := by cases h

end Blanc.Chain
