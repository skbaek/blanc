import Blanc.Composition.Uniswap.V4.Usdc.TraceAttempt

/-! # Usability in an attempt starting outside the token account

Inside a manager, follow all its calls even if it reverts. At any other
callee the attempt records its own two ends and only its retained children.
The role restrictions are needed only on calls in that same record.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4.Headline Blanc.V4.Proof

variable {hist : History} {landing : BlockInProgress hist} {root : TopLevel.Execution}
    {freshAt readAt : Nat} {r : Address} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {c : CallTried}

private theorem keeps_of_outside : ∀ (items : List Item),
    (∀ made body after, Item.call made body after ∈ ownCalls items →
      ¬ Lp.Ours made.message.context → KeepsUsdcUsable r [.call made body after]) →
    KeepsUsdcUsable r items
  | [], _, _, _, _, mem => by rw [everywhere] at mem; cases mem
  | .step b :: rest, holds, made, body, after, mem => by
    rw [everywhere] at mem
    rcases List.mem_cons.mp mem with clash | mem
    · cases clash
    rw [ownCalls] at holds
    exact keeps_of_outside rest holds made body after mem
  | .call m i a :: rest, holds, made, body, after, mem => by
    rw [everywhere] at mem
    rw [ownCalls] at holds
    have tail := keeps_of_outside rest (fun _ _ _ seen =>
      holds _ _ _ (List.mem_cons_of_mem _ (List.mem_append_right _ seen)))
    by_cases ours : Lp.Ours m.message.context
    · rw [ite_eq_left ours] at holds
      rcases List.mem_cons.mp mem with eq | mem
      · cases eq
        intro runs
        rw [outside_managers _ ours] at runs
        cases runs
      rcases List.mem_append.mp mem with inner | later
      · exact keeps_of_outside i (fun _ _ _ seen =>
          holds _ _ _ (List.mem_cons_of_mem _ (List.mem_append_left _ seen))) made body after inner
      · exact tail made body after later
    · have here := holds m i a List.mem_cons_self ours
      rcases List.mem_cons.mp mem with eq | mem
      · exact here made body after (by rw [everywhere]; exact List.mem_cons.mpr (.inl eq))
      rcases List.mem_append.mp mem with inner | later
      · exact here made body after (by
          rw [everywhere, everywhere, List.append_nil]
          exact List.mem_cons_of_mem _ inner)
      · exact tail made body after later
termination_by items => sizeOf items

theorem Live.keepsBody (live : Live landing root freshAt readAt r)
    (tried : TriedOutside usdc landing tx admitted root c)
    (clear : RunsAs usdc c.made.call.message.context = false)
    (roles : UsdcRolesSendNothing r (keeping Lp.Ours c.made.inside)) :
    KeepsUsdcUsable r (keeping Lp.Ours c.made.inside) := by
  apply keeps_of_outside
  intro made body after mem other
  have held := callsWithin_of_mem_everywhere (Proof.mem_everywhere_of_ownCalls _ mem)
  have conduct : UsdcRolesSendNothing r [.call made body after] := by
    intro m i a listed
    obtain ⟨_, also⟩ := held _ _ _ listed
    exact roles _ _ _ also
  obtain ⟨child, actual, sub⟩ := call_in_attempt_body (hit := ⟨made, body, after⟩)
    outside_managers tried.1 tried.2 clear mem
  have eq : body = _ := sub.inside other
  have msg : made = _ := sub.made
  have post : after = _ := sub.after
  rw [eq, msg, post] at conduct ⊢
  exact live.keepsEffects (tx := tx) (admitted := admitted) (c := child) ⟨actual, sub.outside⟩ conduct

/-- Usability through the blocks and prefix, and in the entire attempt.
Only a call starting as the proxy needs separate treatment for its body. -/
theorem Live.keepsThrough (live : Live landing root freshAt readAt r)
    (tried : TriedOutside usdc landing tx admitted root c)
    (roles : UsdcRolesSilent hist readAt landing c r)
    (proxy : RunsAs usdc c.made.call.message.context = true →
      KeepsUsdcUsable r (keeping Lp.Ours c.made.inside)) :
    UsdcKeptUsable hist readAt landing c r := by
  refine ⟨?_, live.keepsEarlier roles.2.1, ?_⟩
  · intro blk mem
    obtain ⟨j, hi, eq⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_drop] at eq
    rw [List.length_drop] at hi
    subst blk
    exact live.reading.keepsInBlock (by omega) (by have := live.reading.read.1; omega) (roles.1 _ mem)
  have earlier := (live.before tried (live.available roles)
    (fun _ _ _ m => roles.2.2 _ _ _ (mem_everywhere_append.mpr (.inl m)))).2.2.1
  have onAttempt : UsdcRolesSendNothing r [c.made.attempt] :=
    fun _ _ _ m => roles.2.2 _ _ _ (mem_everywhere_append.mpr (.inr m))
  intro made body after mem
  rcases mem_everywhere_append.mp mem with before | here
  · exact earlier _ _ _ before
  rw [CallMade.attempt, everywhere, everywhere, List.append_nil] at here
  rcases List.mem_cons.mp here with eq | inner
  · cases eq
    have all := live.keepsEffects tried
    apply all _ _ _ _ (by rw [everywhere]; exact List.mem_cons_self)
    apply CallsWithin.forall (Q := fun made _ => _) _ onAttempt
    apply callsWithin_call
    split
    · exact callsWithin_kept _ _
    intro _ _ _ m
    rw [everywhere] at m
    exact nomatch m
  by_cases who : RunsAs usdc c.made.call.message.context = true
  · exact proxy who _ _ _ inner
  refine live.keepsBody tried (Bool.eq_false_iff.mpr who) ?_ _ _ _ inner
  intro _ _ _ member
  apply onAttempt
  rw [CallMade.attempt, everywhere, everywhere, List.append_nil]
  exact List.mem_cons_of_mem _ member

end Blanc.V4.Usdc.Trace
