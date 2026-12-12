import Blanc.Chain.TriedCallSites
import Blanc.Chain.HistoryInProgress

/-!
# One list's calls among another's (contract-neutral)

`CallsWithin xs ys`: every call listed in everything that happened in `xs` (`everywhere`) is listed
in everything that happened in `ys`, with the same call and world after, though perhaps with
another list of what its code did. A statement that asks something of every call listed in `ys`,
and reads of each call only the call and the world after it, then holds of `xs`
(`CallsWithin.forall`).

What `keeping` prunes is within what it prunes from (`callsWithin_keeping`), and what is listed
inside a listed call is within the list (`callsWithin_of_mem_everywhere`). So what a call kept, or
tried with outside code's failed calls pruned, is within what it tried.
-/

namespace Blanc.Chain.CallView

open Jaune Blanc.Chain

/-- **Every call listed in `xs` is listed in `ys`**, nested calls included, with the same call and
world after. -/
def CallsWithin (xs ys : List Item) : Prop :=
  ∀ made inside after, Item.call made inside after ∈ everywhere xs →
    ∃ inside', Item.call made inside' after ∈ everywhere ys

theorem CallsWithin.refl (xs : List Item) : CallsWithin xs xs :=
  fun _ inside _ member => ⟨inside, member⟩

theorem CallsWithin.trans {xs ys zs : List Item} (h : CallsWithin xs ys) (h' : CallsWithin ys zs) :
    CallsWithin xs zs := by
  intro made inside after member
  obtain ⟨inside', member'⟩ := h made inside after member
  exact h' made inside' after member'

theorem CallsWithin.append {xs ys zs : List Item} (h : CallsWithin xs zs) (h' : CallsWithin ys zs) :
    CallsWithin (xs ++ ys) zs := by
  intro made inside after member
  rcases CallView.mem_everywhere_append.mp member with member | member
  · exact h made inside after member
  · exact h' made inside after member

theorem callsWithin_append_left (xs ys : List Item) : CallsWithin xs (xs ++ ys) :=
  fun _ inside _ member => ⟨inside, CallView.mem_everywhere_append.mpr (.inl member)⟩

theorem callsWithin_append_right (xs ys : List Item) : CallsWithin ys (xs ++ ys) :=
  fun _ inside _ member => ⟨inside, CallView.mem_everywhere_append.mpr (.inr member)⟩

/-- Within on both sides of an append. -/
theorem CallsWithin.append_both {xs ys xs' ys' : List Item} (h : CallsWithin xs xs')
    (h' : CallsWithin ys ys') : CallsWithin (xs ++ ys) (xs' ++ ys') :=
  (h.trans (callsWithin_append_left xs' ys')).append (h'.trans (callsWithin_append_right xs' ys'))

/-- **What `keeping` lists is within what it prunes.** -/
theorem callsWithin_keeping (followed : CallContext → Prop) (items : List Item) :
    CallsWithin (keeping followed items) items :=
  fun _ _ _ member => mem_everywhere_keeping followed items member

/-- **A call is within itself with what its code did replaced by what of it is within.** -/
theorem callsWithin_call {made : Call} {inside inside' : List Item} {after : World}
    (h : CallsWithin inside' inside) :
    CallsWithin [Item.call made inside' after] [Item.call made inside after] := by
  intro m i a member
  rw [everywhere, everywhere, List.append_nil] at member
  rw [everywhere, everywhere, List.append_nil]
  rcases List.mem_cons.mp member with here | member
  · cases here
    exact ⟨inside, List.mem_cons_self⟩
  · obtain ⟨i', member'⟩ := h m i a member
    exact ⟨i', List.mem_cons_of_mem _ member'⟩

/-- **A call listed in a list, with what its code did, is within the list.** -/
theorem callsWithin_of_mem_everywhere {made : Call} {inside : List Item} {after : World} :
    ∀ {ys : List Item}, Item.call made inside after ∈ everywhere ys →
      CallsWithin [Item.call made inside after] ys
  | [], member => by
    rw [everywhere] at member
    cases member
  | .step b :: rest, member => by
    rw [everywhere] at member
    rcases List.mem_cons.mp member with here | member
    · cases here
    · intro m i a seen
      obtain ⟨i', seen'⟩ := callsWithin_of_mem_everywhere member m i a seen
      exact ⟨i', by rw [everywhere]; exact List.mem_cons_of_mem _ seen'⟩
  | .call c ci ca :: rest, member => by
    rw [everywhere] at member
    rcases List.mem_cons.mp member with here | member
    · cases here
      intro m i a seen
      refine ⟨i, ?_⟩
      rw [everywhere, everywhere, List.append_nil] at seen
      rw [everywhere]
      rcases List.mem_cons.mp seen with here | seen
      · exact here ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ seen)
    · intro m i a seen
      rcases List.mem_append.mp member with member | member
      · obtain ⟨i', seen'⟩ := callsWithin_of_mem_everywhere member m i a seen
        exact ⟨i', by rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_left _ seen')⟩
      · obtain ⟨i', seen'⟩ := callsWithin_of_mem_everywhere member m i a seen
        exact ⟨i', by rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_right _ seen')⟩
termination_by ys => sizeOf ys

/-- **A statement of every listed call, reading the call and the world after it, carries to a list
within.** -/
theorem CallsWithin.forall {xs ys : List Item} (h : CallsWithin xs ys) {Q : Call → World → Prop}
    (all : ∀ made inside after, Item.call made inside after ∈ everywhere ys → Q made after) :
    ∀ made inside after, Item.call made inside after ∈ everywhere xs → Q made after := by
  intro made inside after member
  obtain ⟨inside', member'⟩ := h made inside after member
  exact all made inside' after member'

/-- The retained calls of a child are still listed when a trace also follows
some failed calls. The child itself is present either way. -/
theorem callsWithin_kept (follow : CallContext → Prop) :
    ∀ items : List Item, CallsWithin (keeping (fun _ => False) items) (keeping follow items)
  | [] => by rw [keeping, keeping]; exact CallsWithin.refl _
  | .step b :: rest => by
    rw [keeping, keeping]
    exact (CallsWithin.refl [.step b]).append_both (callsWithin_kept follow rest)
  | .call made inside after :: rest => by
    rw [keeping, keeping]
    refine (callsWithin_call (made := made) (after := after) ?_).append_both
      (callsWithin_kept follow rest)
    rw [ite_eq_right (fun h : False => h)]
    by_cases seen : follow made.message.context
    · rw [ite_eq_left seen]
      split
      · exact callsWithin_kept follow inside
      · intro _ _ _ mem
        rw [everywhere] at mem
        exact nomatch mem
    · rw [ite_eq_right seen]
      exact CallsWithin.refl _
termination_by items => sizeOf items

end Blanc.Chain.CallView
