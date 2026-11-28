import Blanc.Chain.ScanFramesFacts
import Blanc.Chain.Root

/-!
# Point order across a nested frame

Running child events start above the child checkpoint's deletion set and restore
that stack on their return. Cutting the recorded list at a point therefore retains
the exact deletion sets and frame flags assigned by the native history.
-/

namespace Blanc.Chain

open Jaune

/-- Traversing a whole frame's events balances its own opens and closes. -/
theorem outerAfter_frame {r : Frame.Running} {out : Except Fault Frame.Exit}
    (t : Frame.Run r (.exit out)) (b : Nat) (c : Bool) (o : List (List Address))
    (path : List Nat) (kept start : Bool) (enc : List CallContext) (counter : Nat) :
    outerAfter b c o (Frame.Run.eventsFrom t path kept start enc counter) = o := by
  cases t with
  | halt | callDoneEnd => rw [Frame.Run.eventsFrom]; rfl
  | next _ rest =>
    rw [Frame.Run.eventsFrom]
    exact outerAfter_frame rest b c o path kept false enc counter
  | callDone _ _ _ rest =>
    rw [Frame.Run.eventsFrom]
    exact outerAfter_frame rest b c o path kept false enc (counter + 1)
  | @callRan _ f _ _ _ raw _ _ _ _ child _ rest =>
    rw [Frame.Run.eventsFrom]
    change outerAfter b c (selfDestructsOf f.checkpoint :: o)
      (_ ++ .exit _ :: _) = o
    rw [outerAfter_append, outerAfter_frame child]
    exact outerAfter_frame rest b c o path kept false enc (counter + 1)
  | @callRanEnd _ f _ _ _ _ _ _ _ child _ =>
    rw [Frame.Run.eventsFrom]
    change outerAfter b c (selfDestructsOf f.checkpoint :: o) (_ ++ [.exit _]) = o
    rw [outerAfter_append, outerAfter_frame child]
    rfl
termination_by sizeOf t
where
  outerAfter_append (b : Nat) (c : Bool) (o : List (List Address))
      (l m : List Frame.Run.Event) :
      outerAfter b c o (l ++ m) = outerAfter b c (outerAfter b c o l) m := by
    induction l generalizing o with
    | nil => rfl
    | cons e l ih =>
      simp only [List.cons_append, outerAfter]
      exact ih _

/-- For a point in a concatenation, the same chronological cut is either inside the first
list or inside the second. -/
theorem drop_at_append {α : Type} {left right : List α} {i : Nat} {x : α}
    (hi : (left ++ right)[i]? = some x) :
    (left[i]? = some x ∧ (left ++ right).drop i = left.drop i ++ right) ∨
      (right[i - left.length]? = some x ∧ (left ++ right).drop i = right.drop (i - left.length)) := by
  by_cases h : i < left.length
  · exact .inl ⟨(List.getElem?_append_left h).symm.trans hi,
      List.drop_append_of_le_length (Nat.le_of_lt h)⟩
  · have hle := Nat.le_of_not_lt h
    rw [List.getElem?_append_right hle] at hi
    exact .inr ⟨hi, by
      rw [List.drop_append, List.drop_eq_nil_of_le hle, List.nil_append]⟩

/-- The part of quietness concerning the externally open deletion sets at a frame point. -/
theorem not_mem_selfDestructs_of_append {a : Address} {s : Frame.State} {outer : List (List Address)}
    (h : a ∉ selfDestructsOf s ++ outer.flatten) :
    a ∉ s.selfDestructs ∧ a ∉ outer.flatten := by
  rw [List.mem_append, not_or] at h
  exact ⟨fun ha => h.1 (Std.HashSet.mem_toList.mpr ha), h.2⟩

end Blanc.Chain
