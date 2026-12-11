import Blanc.Chain.HistoryFrames

/-!
# What `everywhereBy` lists, `everywhere` lists

`everywhereBy late` only moves some calls later in the walk (`HistoryFrames`), so every item it
lists is among `everywhere`'s (`mem_everywhere_of_everywhereBy`). And what a frame's spine node
contributes is among what the frame did, flattened (`mem_everywhere_did_of_node`).
-/

namespace Blanc.Chain.CallView

open Jaune Blanc.Chain

/-- An item of `everywhere (a ++ b)` is an item of `everywhere a` or of `everywhere b`. -/
theorem mem_everywhere_append {x : Item} {a b : List Item} :
    x ∈ everywhere (a ++ b) ↔ x ∈ everywhere a ∨ x ∈ everywhere b := by
  induction a with
  | nil => simp only [List.nil_append, everywhere, List.not_mem_nil, false_or]
  | cons head tail ih =>
    cases head with
    | step before =>
      simp only [List.cons_append, everywhere, List.mem_cons, ih, or_assoc]
    | call made inside after =>
      simp only [List.cons_append, everywhere, List.mem_cons, List.mem_append, ih, or_assoc]

/-- **Every item `everywhereBy` lists, `everywhere` lists.** -/
theorem mem_everywhere_of_everywhereBy (late : Call → List Item → Bool) :
    ∀ (items : List Item) {x : Item}, x ∈ everywhereBy late items → x ∈ everywhere items
  | [], x, member => by rw [everywhereBy] at member; exact (List.not_mem_nil member).elim
  | .step before :: rest, x, member => by
    rw [everywhereBy] at member
    rw [everywhere]
    rcases List.mem_cons.mp member with here | later
    · exact here ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_everywhere_of_everywhereBy late rest later)
  | .call made inside after :: rest, x, member => by
    rw [everywhereBy] at member
    rw [everywhere]
    have inside_of : ∀ {y : Item}, y ∈ everywhere inside →
        y ∈ Item.call made inside after :: (everywhere inside ++ everywhere rest) :=
      fun h => List.mem_cons_of_mem _ (List.mem_append_left _ h)
    have rest_of : ∀ {y : Item}, y ∈ everywhere rest →
        y ∈ Item.call made inside after :: (everywhere inside ++ everywhere rest) :=
      fun h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
    have split : ∀ {y : Item}, y ∈ everywhere (splitAfterFirstCall inside).1 ∨
        y ∈ everywhere (splitAfterFirstCall inside).2 → y ∈ everywhere inside := by
      intro y h
      have whole := mem_everywhere_append.mpr h
      have eq : (splitAfterFirstCall inside).1 ++ (splitAfterFirstCall inside).2 = inside := by
        clear * -
        induction inside with
        | nil => rfl
        | cons item rest ih =>
          cases item with
          | step before =>
            simp only [splitAfterFirstCall, List.cons_append]
            exact congrArg (Item.step before :: ·) ih
          | call made inside after => rfl
      rw [eq] at whole
      exact whole
    split at member
    · simp only [List.mem_append, List.mem_cons] at member
      rcases member with ((first | here | second) | later)
      · exact inside_of (split (.inl (mem_everywhere_of_everywhereBy late _ first)))
      · exact here ▸ List.mem_cons_self
      · exact inside_of (split (.inr (mem_everywhere_of_everywhereBy late _ second)))
      · exact rest_of (mem_everywhere_of_everywhereBy late rest later)
    · rcases List.mem_cons.mp member with here | later
      · exact here ▸ List.mem_cons_self
      rcases List.mem_append.mp later with deeper | later
      · exact inside_of (mem_everywhere_of_everywhereBy late inside deeper)
      · exact rest_of (mem_everywhere_of_everywhereBy late rest later)
termination_by items => sizeOf items
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | (have := (splitAfterFirstCall_size inside).1; omega)
    | (have := (splitAfterFirstCall_size inside).2; omega)

/-- **What a spine node contributes is among what the frame did**, flattened. -/
theorem mem_everywhere_did_of_node {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) {m : Frame.Run.Node} (member : m ∈ Frame.Run.spine t) {x : Item}
    (hx : x ∈ nodeItems m) : x ∈ everywhere (did t) := by
  rw [everywhere_did_eq_spine]
  exact List.mem_flatMap.mpr ⟨m, member, hx⟩

end Blanc.Chain.CallView
