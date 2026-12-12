import Blanc.Lift.CallKeepWorld
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTakeSolvencyPair

/-! # Reached contract frames inside a raw withdrawal attempt -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift

/-- Once a contract-owned frame occurs in the trace, each call made inside that frame is in the
same trace. The containing frame is allowed to revert. -/
theorem ownCalls_of_nested {made : Call} {inside : List Item} {after : World} {i : Item}
    (ours : Lp.Ours made.message.context) (within : i ∈ ownCalls inside) :
    ∀ items, Item.call made inside after ∈ ownCalls items → i ∈ ownCalls items
  | [], seen => by rw [ownCalls] at seen; exact (List.not_mem_nil seen).elim
  | .step _ :: rest, seen => by
    rw [ownCalls] at seen ⊢
    exact ownCalls_of_nested ours within rest seen
  | .call c body w :: rest, seen => by
    rw [ownCalls] at seen ⊢
    rcases List.mem_cons.mp seen with same | tail
    · cases same
      rw [ite_eq_left ours]
      exact List.mem_cons_of_mem _ (List.mem_append_left _ within)
    · apply List.mem_cons_of_mem
      rcases List.mem_append.mp tail with child | later
      · by_cases take : Lp.Ours c.message.context
        · rw [ite_eq_left take] at child ⊢
          exact List.mem_append_left _ (ownCalls_of_nested ours within body child)
        · rw [ite_eq_right take] at child
          exact (List.not_mem_nil child).elim
      · exact List.mem_append_right _ (ownCalls_of_nested ours within rest later)
termination_by items => sizeOf items

/-- A reached spawn whose child entered contract code identifies the child's actual run.
The called frame can finish in any way. This supplies the raw call scope used by the payment
rules before success of the withdrawal has been proved. -/
theorem withdrawal_reached_child_run {root site running : Frame.Running} {exit : Except Fault Frame.Exit}
    {child : Frame} {pending : Pending} {pc : Nat}
    (run : Frame.Run root (.exit exit)) (prefixPath : Frame.Run.Prefix root site)
    (spawn : step site = .ok (.spawn child pending pc)) (entered : enter child = .run running)
    (ours : Lp.Ours child.message.context) :
    ∃ raw, ∃ nested : Frame.Run running (.exit raw),
      ∀ i ∈ ownCalls (tried nested), i ∈ ownCalls (tried run) := by
  obtain ⟨made, inside, after, _, message, item, seen, _⟩ := payment_at_reached_site run prefixPath spawn
  rcases item with ⟨_, done, _⟩ | ⟨_, actual, raw, nested, begins, _, _, contents⟩
  · rw [entered] at done
    contradiction
  · cases begins.symm.trans entered
    refine ⟨raw, nested, fun i hit => ?_⟩
    exact ownCalls_of_nested (message ▸ ours) (contents ▸ hit) _ seen

/-- At the manager's transfer site, the raw payment record follows from the two actual
spawns and the callback's presence in the outer request, even for a failing recipient. -/
theorem reachedPayment_of_take {root : CallMade} {callback takeSite takeEntry paymentSite : Frame.Running}
    {exit : Except Fault Frame.Exit} {take child : Frame} {p0 p1 : Pending} {pc0 pc1 : Nat}
    (run : Frame.Run callback (.exit exit))
    (scope : ∀ i ∈ ownCalls (tried run), i ∈ ownCalls root.inside)
    (atTake : Frame.Run.Prefix callback takeSite)
    (spawnTake : step takeSite = .ok (.spawn take p0 pc0))
    (entered : enter take = .run takeEntry) (ours : Lp.Ours take.message.context)
    (atPayment : Frame.Run.Prefix takeEntry paymentSite)
    (spawnPayment : step paymentSite = .ok (.spawn child p1 pc1)) :
    ∃ c, c.call.caller = some paymentSite.context ∧ Lp.ReachedPayment root child c := by
  obtain ⟨_, actual, inCallback⟩ := withdrawal_reached_child_run run atTake spawnTake entered ours
  obtain ⟨made, inside, after, caller, message, item, seen, resumed⟩ :=
    payment_at_reached_site actual atPayment spawnPayment
  refine ⟨⟨made, inside, after⟩, caller, message, item, scope _ (inCallback _ seen), ?_⟩
  intro out gas meter world sub trail success
  have initial := RunInvariants.enterWith_run_invariant (RunInvariants.Frame.start_invariant take) entered
  have settles := (reaches_of_prefix atPayment).resume_success initial.2 spawnPayment (returns_of_callItem item success)
  rw [success, resumeCaller, settles] at resumed
  exact resumed _ rfl

end Blanc.V4.Headline
