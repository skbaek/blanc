import Blanc.Chain.HistoryFrames

/-!
# Membership in the effect-order walk

`everywhereBy late items` lists the same items as `everywhere items`, only some calls at a later
place (`HistoryFrames.lean`). So an item is in the one walk exactly when it is in the other
(`mem_everywhereBy`), whatever `late` picks out.
-/

namespace Blanc.Chain.CallView

/-- An item is in `everywhere` of a join exactly when it is in `everywhere` of one part. -/
theorem mem_everywhere_append (left right : List Item) (x : Item) :
    x ∈ everywhere (left ++ right) ↔ x ∈ everywhere left ∨ x ∈ everywhere right := by
  induction left with
  | nil => simp only [List.nil_append, everywhere, List.not_mem_nil, false_or]
  | cons head tail ih =>
    cases head with
    | step before =>
      simp only [List.cons_append, everywhere, List.mem_cons, ih, or_assoc]
    | call made inside after =>
      simp only [List.cons_append, everywhere, List.mem_cons, List.mem_append, ih, or_assoc]

/-- An item is in `everywhere` of a list exactly when it is in `everywhere` of one of its two
halves around its first call. -/
theorem mem_everywhere_splitAfterFirstCall (items : List Item) (x : Item) :
    x ∈ everywhere (splitAfterFirstCall items).1 ∨ x ∈ everywhere (splitAfterFirstCall items).2 ↔
      x ∈ everywhere items := by
  induction items with
  | nil => simp only [splitAfterFirstCall, everywhere, List.not_mem_nil, or_self]
  | cons item rest ih =>
    cases item with
    | step before =>
      simp only [splitAfterFirstCall, everywhere, List.mem_cons, or_assoc, ih]
    | call made inside after =>
      rw [splitAfterFirstCall, ← mem_everywhere_append, List.singleton_append]

/-- **The effect-order walk lists the items `everywhere` lists**: an item is in
`everywhereBy late items` exactly when it is in `everywhere items`, for any `late`. -/
theorem mem_everywhereBy (late : Call → List Item → Bool) :
    ∀ (items : List Item) (x : Item), x ∈ everywhereBy late items ↔ x ∈ everywhere items
  | [], x => by rw [everywhereBy, everywhere]
  | .step before :: rest, x => by
    rw [everywhereBy, everywhere, List.mem_cons, List.mem_cons, mem_everywhereBy late rest x]
  | .call made inside after :: rest, x => by
    rw [everywhereBy, everywhere]
    have split : x ∈ everywhere inside ↔
        x ∈ everywhere (splitAfterFirstCall inside).1 ∨ x ∈ everywhere (splitAfterFirstCall inside).2 := by
      exact (mem_everywhere_splitAfterFirstCall inside x).symm
    by_cases isLate : late made inside = true
    · rw [ite_eq_left isLate]
      simp only [List.mem_append, List.mem_cons, mem_everywhereBy late (splitAfterFirstCall inside).1 x,
        mem_everywhereBy late (splitAfterFirstCall inside).2 x, mem_everywhereBy late rest x, split]
      tauto
    · rw [ite_eq_right isLate]
      simp only [List.mem_append, List.mem_cons, mem_everywhereBy late inside x,
        mem_everywhereBy late rest x]
termination_by items => sizeOf items
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := (splitAfterFirstCall_size inside).1; omega)
    | (have := (splitAfterFirstCall_size inside).2; omega)

end Blanc.Chain.CallView
