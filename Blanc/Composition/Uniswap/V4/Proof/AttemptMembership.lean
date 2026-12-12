import Blanc.Chain.CallsWithin
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalCall

/-! # Locating calls of a withdrawal attempt in the transaction trace -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- The calls `ownCalls` lists are listed. -/
theorem mem_everywhere_of_ownCalls : ∀ (items : List Item) {x : Item}, x ∈ ownCalls items → x ∈ everywhere items
  | [], _, member => by
    rw [ownCalls] at member
    cases member
  | .step b :: rest, x, member => by
    rw [ownCalls] at member
    rw [everywhere]
    exact List.mem_cons_of_mem _ (mem_everywhere_of_ownCalls rest member)
  | .call c i a :: rest, x, member => by
    rw [ownCalls] at member
    rw [everywhere]
    rcases List.mem_cons.mp member with h | h
    · rw [h]
      exact List.mem_cons_self
    · rcases List.mem_append.mp h with h | h
      · by_cases ours : Lp.Ours c.message.context
        · rw [ite_eq_left ours] at h
          exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_everywhere_of_ownCalls i h))
        · rw [ite_eq_right ours] at h
          cases h
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_everywhere_of_ownCalls rest h))
termination_by items => sizeOf items

/-- A call `callsAmong` lists is a call item of the list. -/
theorem mem_of_callsAmong {items : List Item} {c : CallMade} (member : c ∈ callsAmong items) :
    Item.call c.call c.inside c.after ∈ items := by
  unfold callsAmong at member
  obtain ⟨x, inItems, eq⟩ := List.mem_filterMap.mp member
  rcases x with b | ⟨m, i, a⟩
  · cases eq
  · cases eq
    exact inItems

/-- **A call tried in a list of items is listed in it**, nested calls included (`everywhere`), with
what it tried and the world after it. -/
theorem mem_everywhere_of_callsTried :
    ∀ (done items : List Item) {c : CallTried}, c ∈ callsTried done items →
      Item.call c.made.call c.made.inside c.made.after ∈ everywhere items
  | _, [], _, member => by
    rw [callsTried] at member
    cases member
  | done, .step before :: rest, _, member => by
    rw [callsTried] at member
    rw [everywhere]
    exact List.mem_cons_of_mem _ (mem_everywhere_of_callsTried _ rest member)
  | done, .call made inside after :: rest, _, member => by
    rw [callsTried] at member
    rw [everywhere]
    rcases List.mem_cons.mp member with rfl | member
    · exact List.mem_cons_self
    rcases List.mem_append.mp member with member | member
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (mem_everywhere_of_callsTried _ inside member))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (mem_everywhere_of_callsTried _ rest member))
termination_by _ items => sizeOf items

/-- **What a call tried, as the premises read it, is within what it tried.** -/
theorem attempt_within (c : CallMade) :
    CallsWithin [c.attempt] [Item.call c.call c.inside c.after] :=
  callsWithin_call (callsWithin_keeping Lp.Ours c.inside)

end Blanc.V4.Proof
