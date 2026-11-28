import Blanc.Chain.EtherHistoryTerminal
import Blanc.Chain.WordsHistoryTrace

/-! Ether accounting across the recorded edges of native operation traces. -/

namespace Blanc.Chain

open Jaune

/-- The amount a recorded call site can move out of the protected account. -/
def pointEtherFlight (a : Address) (p : Point) : Nat :=
  match p.visit with
  | some v =>
    if RunsAs a v.node.start.context = true then
      match spawnOf v with
      | some sp => if sp.child.message.transfersValue then sp.child.message.context.value.toNat else 0
      | none => 0
    else 0
  | none => 0

/-- The amount a first visit records as its incoming call value. -/
def pointEtherSlack (a : Address) (p : Point) : Nat :=
  match p.visit with
  | some v =>
    if v.frameStart = true ∧ RunsAs a v.node.start.context = true then
      v.node.start.context.value.toNat
    else 0
  | none => 0

/-- The outgoing terms, plus the change of balance, at one actual successor. -/
def EtherMove (a : Address) (p q : Point) : Prop :=
  pointEtherFlight a q + pointEtherSlack a q + bal p.world.state a ≤
    pointEtherFlight a p + pointEtherSlack a p + bal q.world.state a

theorem EtherMove.of_marker {a : Address} {p q : Point} (hv : q.visit = none)
    (h : bal p.world.state a ≤ bal q.world.state a) : EtherMove a p q := by
  unfold EtherMove pointEtherFlight pointEtherSlack
  rw [hv]
  change 0 + 0 + bal p.world.state a ≤ _
  omega

/-- An edge in the outer subset of the actual trace. The cut is the first block covered by
the supply bound. A visited source must be below the modulus, and a first protected visit
cannot spawn a call at that entry instruction. -/
def EtherOuterPair (a : Address) (code : ByteArray) (cut : Nat) (p q : Point) : Prop :=
  p.kept = true → q.restored = false → p.world.state.getCode a = code →
    q.world.state.getCode a = code → SafeTerminal a p →
    (p.tip = false → totalEther p.world.state < 2 ^ 256) →
    (∀ v, q.visit = some v → RunsAs a v.node.start.context = true → spawnOf v = none) →
    OuterEdge p q → cut ≤ q.block → EtherMove a p q

/-- The required accounting at actual adjacent positions of a list of points. -/
def EtherOuterPairs (a : Address) (code : ByteArray) (cut : Nat) (ps : List Point) : Prop :=
  ∀ i p q, ps[i]? = some p → ps[i + 1]? = some q → EtherOuterPair a code cut p q

theorem etherOuterPairs_single {a : Address} {code : ByteArray} {cut : Nat} (p : Point) :
    EtherOuterPairs a code cut [p] := by
  intro i p q _ hq
  rw [List.getElem?_cons_succ, List.getElem?_nil] at hq
  cases hq

theorem etherOuterPairs_append {a : Address} {code : ByteArray} {cut : Nat} {xs ys : List Point}
    (hx : EtherOuterPairs a code cut xs) (hy : EtherOuterPairs a code cut ys)
    (seam : ∀ p q, xs.getLast? = some p → ys.head? = some q → EtherOuterPair a code cut p q) :
    EtherOuterPairs a code cut (xs ++ ys) := by
  intro i p q hp hq
  by_cases hi : i < xs.length
  · rw [List.getElem?_append_left hi] at hp
    by_cases hi' : i + 1 < xs.length
    · rw [List.getElem?_append_left hi'] at hq
      exact hx i p q hp hq
    · have hil : xs.length - 1 = i := by omega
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

/-- A recorded operation trace starts with a plain marker whose balance agrees with or
increases its starting balance. Its final plain marker records the exact resulting state. -/
structure EtherOuterTrace (a : Address) (code : ByteArray) (cut : Nat)
    (before after : State) (ps : List Point) : Prop where
  pairs : EtherOuterPairs a code cut ps
  first : ∀ p, ps.head? = some p → Plain p ∧
    (before.getCode a = code → cut ≤ p.block → bal before a ≤ bal p.world.state a)
  last : ∀ p, ps.getLast? = some p → Plain p ∧ p.world.state = after
  empty : ps = [] → after = before

theorem EtherOuterTrace.nil (a : Address) (code : ByteArray) (cut : Nat) (s : State) :
    EtherOuterTrace a code cut s s [] :=
  ⟨fun _ _ _ h => (nomatch h), fun _ h => (nomatch h), fun _ h => (nomatch h), fun _ => rfl⟩

theorem EtherOuterTrace.append {a : Address} {code : ByteArray} {cut : Nat}
    {pre mid post : State} {xs ys : List Point}
    (hx : EtherOuterTrace a code cut pre mid xs) (hy : EtherOuterTrace a code cut mid post ys) :
    EtherOuterTrace a code cut pre post (xs ++ ys) where
  pairs := etherOuterPairs_append hx.pairs hy.pairs fun p q hp hq _ _ hc _ _ _ _ _ hb => by
    obtain ⟨_, hm⟩ := hx.last p hp
    obtain ⟨hplain, hbalance⟩ := hy.first q hq
    apply EtherMove.of_marker hplain.1
    rw [hm]
    exact hbalance (hm ▸ hc) hb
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

/-- A plain observation whose balance is obtained from the trace's incoming state. -/
theorem EtherOuterTrace.marker {a : Address} {code : ByteArray} {cut : Nat} {s t : State} {p : Point}
    (hplain : Plain p) (ht : p.world.state = t)
    (h : s.getCode a = code → cut ≤ p.block → bal s a ≤ bal t a) :
    EtherOuterTrace a code cut s t [p] where
  pairs := etherOuterPairs_single _
  first q hq := by cases hq; exact ⟨hplain, fun hc hc' => ht ▸ h hc hc'⟩
  last q hq := by cases hq; exact ⟨hplain, ht⟩
  empty h := by cases h

end Blanc.Chain
