import Blanc.Uniswap.V4.Headline.WithdrawalCall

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

/-- A direct child is tried with no active frame of `a` if the caller and its
ancestors run outside `a`. Earlier, completed siblings add no active steps. -/
theorem tried_direct {a : Address} {before items : List Item} {c : CallMade}
    (member : Item.call c.call c.inside c.after ∈ items)
    (prior : ∀ b, Item.step b ∈ before → RunsAs a b.context = false)
    (outside : ∀ b, Item.step b ∈ items → RunsAs a b.context = false) :
    ∃ priorItems, (⟨priorItems, c⟩ : CallTried) ∈ callsTried before items ∧
      NoFrameInProgress a ⟨priorItems, c⟩ := by
  induction items generalizing before with
  | nil => cases member
  | cons i rest ih =>
    have later := fun b h => outside b (List.mem_cons_of_mem _ h)
    cases i with
    | step r =>
      rw [callsTried]
      rcases List.mem_cons.mp member with bad | h
      · cases bad
      refine ih h (fun b hb => ?_) later
      rcases List.mem_append.mp hb with old | now
      · exact prior b old
      · exact outside b (List.mem_cons.mpr (.inl (List.mem_singleton.mp now)))
    | call made inside after =>
      rw [callsTried]
      rcases List.mem_cons.mp member with eq | h
      · obtain ⟨rfl, rfl, rfl⟩ := Item.call.inj eq
        exact ⟨_, List.mem_cons_self, prior⟩
      obtain ⟨priorItems, seen, safe⟩ := ih h (before := before ++ [Item.call made
        (if succeeded made.result then keeping (fun _ => False) inside else []) after])
        (fun b hb => prior b (by
          rcases List.mem_append.mp hb with old | now
          · exact old
          · cases List.mem_singleton.mp now)) later
      exact ⟨priorItems, List.mem_cons_of_mem _ (List.mem_append_right _ seen), safe⟩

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
