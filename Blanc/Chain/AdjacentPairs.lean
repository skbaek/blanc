/-!
# A relation at every two adjacent positions of a list

Contract-neutral, over any element type: the index form "`R p q` whenever `p` and `q` stand at
positions `i` and `i + 1`" is kept by appending two lists whose seam is related. The edge
predicates of a history's traces (`OuterPairs`, `EtherOuterPairs`) are instances.
-/

namespace Blanc.Chain

/-- A one-element list has no two adjacent positions. -/
theorem adjacentPairs_singleton {α : Type _} {R : α → α → Prop} (a : α) :
    ∀ i p q, [a][i]? = some p → [a][i + 1]? = some q → R p q := by
  intro i p q _ hq
  rw [List.getElem?_cons_succ, List.getElem?_nil] at hq
  cases hq

/-- Adjacent positions of an append lie in one side or straddle its last and first element. -/
theorem adjacentPairs_append {α : Type _} {R : α → α → Prop} {xs ys : List α}
    (hx : ∀ i p q, xs[i]? = some p → xs[i + 1]? = some q → R p q)
    (hy : ∀ i p q, ys[i]? = some p → ys[i + 1]? = some q → R p q)
    (seam : ∀ p q, xs.getLast? = some p → ys.head? = some q → R p q) :
    ∀ i p q, (xs ++ ys)[i]? = some p → (xs ++ ys)[i + 1]? = some q → R p q := by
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

end Blanc.Chain
