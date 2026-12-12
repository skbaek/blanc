import Blanc.Chain.CallsWithin
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalCall

/-! # A nested request belongs to the same transaction

The list of calls tried includes children under a failed parent. When reading what a parent
kept, we use a direct child and its own success fact.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView

theorem callsTried_inside {outer inner : CallTried}
    (nested : inner ∈ callsTried outer.before outer.made.inside) :
    ∀ (done items : List Item), outer ∈ callsTried done items → inner ∈ callsTried done items
  | _, [], h => by rw [callsTried] at h; cases h
  | done, .step b :: rest, h => by
    rw [callsTried] at h ⊢
    exact callsTried_inside nested _ rest h
  | done, .call made inside after :: rest, h => by
    rw [callsTried] at h ⊢
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp h with rfl | h
    · exact List.mem_append_left _ nested
    rcases List.mem_append.mp h with h | h
    · exact List.mem_append_left _ (callsTried_inside nested done inside h)
    · exact List.mem_append_right _ (callsTried_inside nested _ rest h)
termination_by _ items => sizeOf items

theorem TriedInNext.inside {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {outer inner : CallTried} (tried : TriedInNext landing tx admitted execution outer)
    (nested : inner ∈ callsTried outer.before outer.made.inside) :
    TriedInNext landing tx admitted execution inner :=
  ⟨tried.1, tried.2.1, by
    rcases List.mem_cons.mp tried.2.2 with rfl | seen
    · exact List.mem_cons_of_mem _ nested
    · exact List.mem_cons_of_mem _ (callsTried_inside nested _ _ seen)⟩

/-- Every instruction directly in the trace runs in the parent context. -/
theorem tried_step_context {r : Frame.Running} {e : Frame.Run.End}
    (t : Frame.Run r e) {b : Frame.Running} (h : Item.step b ∈ tried t) :
    b.context = r.context := by
  induction t with
  | stop => rw [tried] at h; cases h
  | halt | callDoneEnd | callRanEnd =>
    simp only [tried, List.mem_cons, List.not_mem_nil, Item.step.injEq, reduceCtorEq, or_false] at h
    rw [h]
  | next _ _ ih =>
    rw [tried, List.mem_cons, Item.step.injEq] at h
    exact h.elim (fun eq => congrArg Frame.Running.context eq) ih
  | callDone _ _ _ _ ih | callRan _ _ _ _ _ _ ih =>
    simp only [tried, List.mem_cons, Item.step.injEq, reduceCtorEq, false_or] at h
    exact h.elim (fun eq => congrArg Frame.Running.context eq) ih

/-- The prefix and the attempted body are covered by the prefix and the whole call. -/
theorem CallTried.withinAttempt (c : CallTried) :
    CallsWithin (c.before ++ keeping Lp.Ours c.made.inside) (c.before ++ [c.made.attempt]) := by
  refine (CallsWithin.refl _).append_both ?_
  intro _ body _ member
  exact ⟨body, by rw [CallMade.attempt, everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_left _ member)⟩

/-- An earlier sibling's retained calls and the rest of the attempt stay
within the attempt, even when the sibling itself ran a manager. -/
theorem siblingWithinAttempt (made : Call) (inside : List Item) (after : World) (rest : List Item) :
    CallsWithin (.call made (if succeeded made.result then keeping (fun _ => False) inside else [])
      after :: keeping Lp.Ours rest) (keeping Lp.Ours (.call made inside after :: rest)) := by
  have h := callsWithin_kept Lp.Ours [.call made inside after]
  simp only [keeping, ↓reduceIte] at h
  rw [keeping]
  exact h.append_both (CallsWithin.refl _)

/-- Pick the prefix of a direct child once. Its active steps are inherited from
the caller's prefix or belong to the caller itself. Completed siblings add none.
The prefix and the manager attempt are both covered by the outer attempt. -/
theorem tried_direct {before items : List Item} {c : CallMade}
    (member : Item.call c.call c.inside c.after ∈ items) (ours : Lp.Ours c.call.message.context) :
    ∃ prior, (⟨prior, c⟩ : CallTried) ∈ callsTried before items ∧
      CallsWithin (prior ++ [c.attempt]) (before ++ keeping Lp.Ours items) ∧
      ∀ b, Item.step b ∈ prior → Item.step b ∈ before ∨ Item.step b ∈ items := by
  induction items generalizing before with
  | nil => cases member
  | cons i rest ih =>
    cases i with
    | step r =>
      rw [callsTried]
      obtain ⟨prior, seen, covered, steps⟩ := ih (before := before ++ [.step r])
        ((List.mem_cons.mp member).resolve_left (by intro h; cases h))
      rw [List.append_assoc, List.singleton_append] at covered
      refine ⟨prior, seen, by rw [keeping]; exact covered, fun b hb => ?_⟩
      rcases steps b hb with earlier | later
      · rcases List.mem_append.mp earlier with old | now
        · exact .inl old
        · exact .inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp now)))
      · exact .inr (List.mem_cons_of_mem _ later)
    | call made inside after =>
      rw [callsTried]
      rcases List.mem_cons.mp member with eq | h
      · obtain ⟨rfl, rfl, rfl⟩ := Item.call.inj eq
        refine ⟨_, List.mem_cons_self, (CallsWithin.refl _).append_both ?_, fun _ hb => .inl hb⟩
        rw [keeping, ite_eq_left ours]
        exact callsWithin_of_mem_everywhere (mem_everywhere List.mem_cons_self)
      obtain ⟨prior, seen, covered, steps⟩ := ih h (before := before ++ [Item.call made
        (if succeeded made.result then keeping (fun _ => False) inside else []) after])
      rw [List.append_assoc] at covered
      refine ⟨prior, List.mem_cons_of_mem _ (List.mem_append_right _ seen),
        covered.trans ((CallsWithin.refl _).append_both ?_), fun b hb => ?_⟩
      · exact siblingWithinAttempt made inside after rest
      rcases steps b hb with earlier | later
      · rcases List.mem_append.mp earlier with old | now
        · exact .inl old
        · cases List.mem_singleton.mp now
      · exact .inr (List.mem_cons_of_mem _ later)

/-- A successful direct child appears in the parent's kept items with its own kept subtree. -/
theorem CallMade.kept_child {outer child : CallMade}
    (member : Item.call child.call child.inside child.after ∈ outer.inside) (ok : succeeded child.call.result = true) :
    child.kept ∈ everywhere [outer.kept] := by
  rw [CallMade.kept, everywhere]
  apply List.mem_cons_of_mem
  apply List.mem_append_left
  apply mem_everywhere
  generalize outer.inside = items at member ⊢
  induction items with
  | nil => cases member
  | cons i items ih =>
    rcases List.mem_cons.mp member with rfl | h
    · simp only [keeping, ↓reduceIte, ok]
      exact List.mem_cons_self
    · cases i <;> rw [keeping] <;> exact List.mem_cons_of_mem _ (ih h)

end Blanc.V4.Headline
