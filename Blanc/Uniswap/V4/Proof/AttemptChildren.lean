import Blanc.Uniswap.V4.Proof.AttemptMembership
import Blanc.Uniswap.V4.Proof.CallTriedReached
import Blanc.Chain.CallFreeKeeps

/-! # The actual calls reached by following the two managers

Track the prefix of each attempted call while walking the managers' code.
Crossing an earlier sibling keeps only its retained calls. Entering a child
adds no completed call to the prefix. Every instruction in an open manager
frame runs outside a third account.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4.Headline

variable {a : Address} {root : TopLevel.Execution} {c : CallTried}

private inductive ManagerSteps (a : Address) : List Item → Prop
  | nil : ManagerSteps a []
  | step {b : Frame.Running} {rest} : RunsAs a b.context = false → ManagerSteps a rest →
      ManagerSteps a (.step b :: rest)
  | call {made : Call} {inside after rest} : (Lp.Ours made.message.context → ManagerSteps a inside) →
      ManagerSteps a rest → ManagerSteps a (.call made inside after :: rest)

private theorem ManagerSteps.run {r : Frame.Running} {e : Frame.Run.End} (run : Frame.Run r e)
    (other : ∀ ctx, Lp.Ours ctx → RunsAs a ctx = false) (clear : RunsAs a r.context = false) :
    ManagerSteps a (tried run) := by
  induction run with
  | stop => rw [tried]; exact .nil
  | halt => rw [tried]; exact .step clear .nil
  | next _ rest ih => rw [tried]; exact .step clear (ih clear)
  | callDone _ _ _ rest ih =>
    rw [tried]
    exact .step clear (.call (fun _ => .nil) (ih clear))
  | callDoneEnd => rw [tried]; exact .step clear (.call (fun _ => .nil) .nil)
  | callRan _ entered child _ rest childIH ih =>
    rw [tried]
    refine .step clear (.call (fun owns => childIH ?_) (ih clear))
    rw [Frame.enter_run_context entered]
    exact other _ owns
  | callRanEnd _ entered child _ childIH =>
    rw [tried]
    refine .step clear (.call (fun owns => childIH ?_) .nil)
    rw [Frame.enter_run_context entered]
    exact other _ owns


private theorem ManagerSteps.of_tried {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    (other : ∀ ctx, Lp.Ours ctx → RunsAs a ctx = false)
    (triedIn : TriedInNext landing tx admitted root c) (outside : NoFrameInProgress a c)
    (clear : RunsAs a c.made.call.message.context = false) : ManagerSteps a c.made.inside := by
  rcases triedInNext_reached (P := fun _ => True) (fun _ _ _ _ _ => trivial)
      trivial triedIn outside with rfl | ⟨G, child⟩ | ⟨_, done⟩
  · apply ManagerSteps.run root.run other
    rw [(Frame.enterWith_run root.entered).2.1]
    exact clear
  · obtain ⟨f, entered, message, _⟩ := child.spawn
    rw [child.inside]
    apply ManagerSteps.run _ other
    rw [Frame.enter_run_context entered, ← message]
    exact clear
  · rw [done.inside]
    exact .nil

private theorem in_children {done items : List Item} (member : c ∈ callsTried done items)
    {child : CallTried} (nested : child ∈ callsTried c.before c.made.inside) :
    child ∈ callsTried done items := by
  cases items with
  | nil => rw [callsTried] at member; cases member
  | cons x rest =>
    cases x with
    | step =>
      rw [callsTried] at member ⊢
      exact in_children member nested
    | call =>
      rw [callsTried] at member ⊢
      apply List.mem_cons_of_mem
      rcases List.mem_cons.mp member with rfl | mem
      · exact List.mem_append_left _ nested
      rcases List.mem_append.mp mem with mem | mem
      · exact List.mem_append_left _ (in_children mem nested)
      · exact List.mem_append_right _ (in_children mem nested)
termination_by sizeOf items

/-- On a manager's path calls into other contracts retain exactly their committed
effects. Calls to manager code also record the paths that failed. -/
structure AttemptChild (a : Address) (done items : List Item) (hit : CallMade) (child : CallTried) : Prop where
  listed : child ∈ callsTried done items
  outside : NoFrameInProgress a child
  before : CallsWithin child.before (done ++ keeping Lp.Ours items)
  made : hit.call = child.made.call
  after : hit.after = child.made.after
  inside : ¬ Lp.Ours hit.call.message.context →
    hit.inside = if succeeded child.made.call.result then keeping (fun _ => False) child.made.inside else []

private theorem ManagerSteps.child {items done : List Item} (steps : ManagerSteps a items)
    (outside : ∀ b, Item.step b ∈ done → RunsAs a b.context = false) {hit : CallMade}
    (mem : Item.call hit.call hit.inside hit.after ∈ ownCalls (keeping Lp.Ours items)) :
    ∃ child, AttemptChild a done items hit child := by
  induction steps generalizing done with
  | nil => rw [keeping, ownCalls] at mem; cases mem
  | @step b rest other _ ih =>
    rw [keeping, ownCalls] at mem
    obtain ⟨child, listed, clear, prior, msg, finish, bodyEq⟩ := ih (done := done ++ [.step b]) (by
      intro r seen
      rcases List.mem_append.mp seen with earlier | here
      · exact outside r earlier
      · cases List.mem_singleton.mp here; exact other) mem
    rw [List.append_assoc, List.singleton_append] at prior
    exact ⟨child, by rw [callsTried]; exact listed, clear, by rw [keeping]; exact prior, msg, finish, bodyEq⟩
  | @call made inside after rest _ _ inner tail =>
    rw [keeping, ownCalls] at mem
    rcases List.mem_cons.mp mem with eq | mem
    · rcases hit with ⟨h, i, f⟩
      dsimp only at eq
      cases eq
      refine ⟨⟨done, ⟨made, inside, after⟩⟩, by rw [callsTried]; exact List.mem_cons_self,
        outside, callsWithin_append_left _ _, rfl, rfl, ?_⟩
      intro other
      exact ite_eq_right other
    rcases List.mem_append.mp mem with mem | mem
    · by_cases ours : Lp.Ours made.message.context
      · rw [ite_eq_left ours, ite_eq_left ours] at mem
        obtain ⟨child, listed, clear, prior, msg, finish, bodyEq⟩ := inner ours outside mem
        refine ⟨child, ?_, clear, ?_, msg, finish, bodyEq⟩
        · rw [callsTried]
          exact List.mem_cons_of_mem _ (List.mem_append_left _ listed)
        · rw [keeping, ite_eq_left ours]
          refine prior.trans ((CallsWithin.refl done).append_both ?_)
          intro _ body _ seen
          exact ⟨body, by rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_left _ seen)⟩
      · rw [ite_eq_right ours] at mem
        cases mem
    · let body := if succeeded made.result then keeping (fun _ => False) inside else []
      obtain ⟨child, listed, clear, prior, msg, finish, bodyEq⟩ := tail (done := done ++ [.call made body after]) (by
        intro r seen
        rcases List.mem_append.mp seen with earlier | here
        · exact outside r earlier
        · cases List.mem_singleton.mp here) mem
      refine ⟨child, ?_, clear, ?_, msg, finish, bodyEq⟩
      · rw [callsTried]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ listed)
      · rw [List.append_assoc] at prior
        rw [keeping]
        refine prior.trans ((CallsWithin.refl done).append_both
          ((callsWithin_call (made := made) (after := after) ?_).append_both (CallsWithin.refl _)))
        split
        · unfold body
          split
          · exact callsWithin_kept _ inside
          · intro _ _ _ member
            rw [everywhere] at member
            exact nomatch member
        · exact CallsWithin.refl _

/-- For the body of any outer call running outside account `a`, follow
the manager frames to a child. Its open ancestors still exclude `a`. -/
theorem call_in_attempt_body {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {hit : CallMade}
    (other : ∀ ctx, Lp.Ours ctx → RunsAs a ctx = false)
    (triedIn : TriedInNext landing tx admitted root c) (outside : NoFrameInProgress a c)
    (clear : RunsAs a c.made.call.message.context = false)
    (mem : Item.call hit.call hit.inside hit.after ∈ ownCalls (keeping Lp.Ours c.made.inside)) :
    ∃ child, TriedInNext landing tx admitted root child ∧
      AttemptChild a c.before c.made.inside hit child := by
  have steps := ManagerSteps.of_tried other triedIn outside clear
  obtain ⟨child, sub⟩ := steps.child (done := c.before) outside (hit := hit) mem
  refine ⟨child, ⟨triedIn.1, triedIn.2.1, List.mem_cons_of_mem _ ?_⟩, sub⟩
  rcases List.mem_cons.mp triedIn.2.2 with rfl | mem
  · exact sub.listed
  · exact in_children mem sub.listed

/-- A call visible along the manager path has an actual prefix in the same
transaction. No new frame of a third account can be in progress. -/
theorem call_of_attempt {hist : History} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {hit : CallMade}
    (other : ∀ ctx, Lp.Ours ctx → RunsAs a ctx = false)
    (triedIn : TriedInNext landing tx admitted root c) (outside : NoFrameInProgress a c)
    (mem : hit ∈ contractCalls [c.made.attempt]) :
    ∃ child, TriedInNext landing tx admitted root child ∧ NoFrameInProgress a child ∧
      CallsWithin child.before (c.before ++ [c.made.attempt]) ∧
      hit.call = child.made.call ∧ hit.after = child.made.after ∧
      (Lp.Ours c.made.call.message.context → ¬ Lp.Ours hit.call.message.context →
        hit.inside = if succeeded child.made.call.result then
          keeping (fun _ => False) child.made.inside else []) := by
  rw [contractCalls_eq] at mem
  have seen := mem_of_callsAmong mem
  rw [CallMade.attempt, ownCalls, ownCalls, List.append_nil] at seen
  rcases List.mem_cons.mp seen with eq | seen
  · obtain ⟨msg, _, post⟩ := Item.call.inj eq
    refine ⟨c, triedIn, outside, callsWithin_append_left _ _, msg, post, ?_⟩
    intro ours notOurs
    exact (notOurs (msg.symm ▸ ours)).elim
  split at seen
  · rename_i ours
    obtain ⟨child, actual, sub⟩ := call_in_attempt_body (hit := hit) other triedIn outside (other _ ours) seen
    refine ⟨child, actual,
      sub.outside, sub.before.trans ((CallsWithin.refl _).append_both ?_),
      sub.made, sub.after, fun _ => sub.inside⟩
    intro _ body _ member
    exact ⟨body, by rw [CallMade.attempt, everywhere, everywhere, List.append_nil]
                    exact List.mem_cons_of_mem _ member⟩
  · cases seen

end Blanc.V4.Proof
