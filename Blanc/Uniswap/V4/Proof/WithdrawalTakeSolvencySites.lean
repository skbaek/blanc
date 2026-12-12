import Blanc.Uniswap.V4.Headline.Withdrawal
import Blanc.Lift.CallKeepRun

/-! # The outside payment in the withdrawal attempt -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView
open Blanc.Lift

private theorem ownCalls_append (left right : List Item) :
    ownCalls (left ++ right) = ownCalls left ++ ownCalls right := by
  induction left with
  | nil => rw [List.nil_append, ownCalls, List.nil_append]
  | cons item rest ih =>
    cases item <;> simp only [List.cons_append, ownCalls, ih, List.append_assoc]

/-- Each call made from the reached instruction occurs in the raw withdrawal
trace. This also identifies the resumed world when the caller takes the
reply. The enclosing frame may end in any outcome. -/
theorem payment_at_reached_site {root site : Frame.Running} {exit : Except Fault Frame.Exit}
    {child : Frame} {pending : Pending} {pc : Nat} (run : Frame.Run root (.exit exit))
    (path : Frame.Run.Prefix root site) (spawn : step site = .ok (.spawn child pending pc)) :
    ∃ made inside after, made.caller = some site.context ∧ made.message = child.message ∧
      CallItemOf child made inside ∧ Item.call made inside after ∈ ownCalls (tried run) ∧
      ∀ state, resumeCaller site.context.block.rules child pending made.result = .ok state →
        after = state.world := by
  have hsite := (Frame.Run.run_eq_of_prefix path).symm.trans ((Frame.run_iff root exit).mp ⟨run⟩)
  obtain ⟨tail⟩ : Nonempty (Frame.Run site (.exit exit)) := (Frame.run_iff site exit).mpr hsite
  rw [Subsingleton.elim run (Frame.Run.append path tail), tried_append, ownCalls_append]
  cases tail with
  | halt h => rw [spawn] at h; cases exit <;> cases h
  | next h rest => cases spawn.symm.trans h
  | callDone h entered resumed rest =>
    cases spawn.symm.trans h
    exact ⟨_, _, _, rfl, rfl, .inl ⟨rfl, entered, rfl, rfl⟩,
      List.mem_append_right _ (by rw [tried, ownCalls, ownCalls]; exact List.mem_cons_self),
      fun state eq => congrArg Frame.State.world (Except.ok.inj (resumed.symm.trans eq))⟩
  | callDoneEnd h entered fault =>
    cases spawn.symm.trans h
    exact ⟨_, _, _, rfl, rfl, .inl ⟨rfl, entered, rfl, rfl⟩,
      List.mem_append_right _ (by rw [tried, ownCalls, ownCalls]; exact List.mem_cons_self),
      fun _ eq => by cases fault.symm.trans eq⟩
  | callRan h entered ran resumed rest =>
    cases spawn.symm.trans h
    exact ⟨_, _, _, rfl, rfl, .inr ⟨rfl, _, _, ran, entered, rfl, rfl, rfl⟩,
      List.mem_append_right _ (by rw [tried, ownCalls, ownCalls]; exact List.mem_cons_self),
      fun state eq => congrArg Frame.State.world (Except.ok.inj (resumed.symm.trans eq))⟩
  | callRanEnd h entered ran fault =>
    cases spawn.symm.trans h
    exact ⟨_, _, _, rfl, rfl, .inr ⟨rfl, _, _, ran, entered, rfl, rfl, rfl⟩,
      List.mem_append_right _ (by rw [tried, ownCalls, ownCalls]; exact List.mem_cons_self),
      fun _ eq => by cases fault.symm.trans eq⟩

/-- A payment found inside a manager or position-manager call also occurs
among the parent's own calls. Apply once for each enclosing contract frame. -/
theorem payment_in_parent {items pre post inside : List Item} {made : Call} {after : World}
    {payment : Item} (listed : items = pre ++ Item.call made inside after :: post)
    (ours : Lp.Ours made.message.context) (seen : payment ∈ ownCalls inside) :
    payment ∈ ownCalls items := by
  rw [listed, ownCalls_append, ownCalls, ite_eq_left ours]
  exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_append_left _ seen))

/-- At a reached payment site with room for the return word, the world in
the call trace agrees with the settled world whenever the payment succeeds.
The trace record exists for failed payments as well. -/
theorem payment_at_reached_site_world {root site : Frame.Running} {exit : Except Fault Frame.Exit}
    {child : Frame} {pending : Pending} {pc : Nat} (run : Frame.Run root (.exit exit))
    (path : Frame.Run.Prefix root site) (spawn : step site = .ok (.spawn child pending pc))
    (room : child.checkpoint.stack.length < 1024) (fork : site.context.block.rules.stateGas = none) :
    ∃ made inside after, made.caller = some site.context ∧ made.message = child.message ∧
      CallItemOf child made inside ∧ Item.call made inside after ∈ ownCalls (tried run) ∧
      ∀ out gas meter world sub trail, made.result = .ok (.success out gas meter world sub trail) →
        after = world := by
  obtain ⟨made, inside, after, caller, message, item, seen, resumed⟩ :=
    payment_at_reached_site run path spawn
  refine ⟨made, inside, after, caller, message, item, seen, ?_⟩
  intro out gas meter world sub trail result
  have settled := Jaune.resume_success site.context.block.rules pending child.checkpoint out gas meter
    world sub trail room (by rw [fork]; intro impossible; cases impossible)
  rw [result, resumeCaller, settled] at resumed
  exact resumed _ rfl

/-- An outside payment reached through manager or position-manager frames
still occurs in the public attempt. Its recorded body follows its outcome,
even if an enclosing frame subsequently fails. -/
theorem payment_mem_kept_ownCalls {made : Call} {inside : List Item} {after : World}
    (outside : ¬ Lp.Ours made.message.context) :
    ∀ items, Item.call made inside after ∈ ownCalls items →
      Item.call made (if succeeded made.result then keeping (fun _ => False) inside else []) after
        ∈ ownCalls (keeping Lp.Ours items)
  | [], found => by rw [ownCalls] at found; cases found
  | .step _ :: rest, found => by
    rw [ownCalls] at found
    rw [keeping, ownCalls]
    exact payment_mem_kept_ownCalls outside rest found
  | .call call body world :: rest, found => by
    classical
    rw [ownCalls] at found
    rw [keeping, ownCalls]
    rcases List.mem_cons.mp found with head | later
    · cases head
      rw [ite_eq_right outside]
      exact List.mem_cons_self
    apply List.mem_cons_of_mem
    rcases List.mem_append.mp later with inner | tail
    · by_cases ours : Lp.Ours call.message.context
      · rw [ite_eq_left ours] at inner
        rw [ite_eq_left ours, ite_eq_left ours]
        exact List.mem_append_left _ (payment_mem_kept_ownCalls outside body inner)
      · rw [ite_eq_right ours] at inner
        cases inner
    · exact List.mem_append_right _ (payment_mem_kept_ownCalls outside rest tail)
termination_by items => sizeOf items

/-- The caller may use the transfer's occurrence in the raw execution of
the withdrawal to invoke the public token rules on its settled record. -/
theorem payment_mem_withdrawalAttempt {root : CallMade} {made : Call} {inside : List Item}
    {after : World} (ours : Lp.Ours root.call.message.context) (outside : ¬ Lp.Ours made.message.context)
    (found : Item.call made inside after ∈ ownCalls root.inside) :
    ⟨made, if succeeded made.result then keeping (fun _ => False) inside else [], after⟩ ∈
      callsAmong (ownCalls [root.attempt]) := by
  have kept := payment_mem_kept_ownCalls outside _ found
  unfold callsAmong
  apply List.mem_filterMap.mpr
  refine ⟨.call made _ after, ?_, rfl⟩
  rw [CallMade.attempt, ownCalls, ite_eq_left ours]
  exact List.mem_cons_of_mem _ (List.mem_append_left _ kept)

/-- The token's promised response applies at an outside transfer found in
the original call trace, including before its success has been proved. -/
theorem TokenPaysOut.at_raw_payment {root : CallMade} {made : Call} {inside : List Item}
    {after : World} {B : RuleBook} {r : Address} {gas depth : Nat}
    (pays : TokenPaysOut B r gas depth root.attempt) (ours : Lp.Ours root.call.message.context)
    (outside : ¬ Lp.Ours made.message.context) (found : Item.call made inside after ∈ ownCalls root.inside) :
    TransferAnswers B r gas depth ⟨made, inside, after⟩ := by
  have recorded := pays _ (by rw [contractCalls_eq]; exact payment_mem_withdrawalAttempt ours outside found)
  exact recorded

/-- The recipient's promised response at a raw ETH payment, with no
assumption on how the payment or the enclosing withdrawal ends. -/
theorem EtherPaysOut.at_raw_payment {root : CallMade} {made : Call} {inside : List Item}
    {after : World} {r : Address} {gas depth : Nat}
    (pays : EtherPaysOut r gas depth root.attempt) (ours : Lp.Ours root.call.message.context)
    (outside : ¬ Lp.Ours made.message.context) (found : Item.call made inside after ∈ ownCalls root.inside) :
    EtherPaymentAnswers r gas depth ⟨made, inside, after⟩ := by
  have recorded := pays _ (by rw [contractCalls_eq]; exact payment_mem_withdrawalAttempt ours outside found)
  exact recorded

/-- The rule for the successful payment includes precisely the work it retained. -/
theorem KeepsRulesInside.at_payment {root : CallMade} {B : RuleBook}
    (rules : KeepsRulesInside B root.attempt) (ours : Lp.Ours root.call.message.context)
    (c : CallMade) (found : Item.call c.call c.inside c.after ∈ ownCalls root.inside)
    (outside : ¬ Lp.Ours c.call.message.context) (success : succeeded c.call.result = true) :
    RulesOver B c.call.start [.call c.call (keeping (fun _ => False) c.inside) c.after] c.after := by
  have listed := payment_mem_withdrawalAttempt ours outside found
  rw [ite_eq_left success] at listed
  exact rules ⟨c.call, keeping (fun _ => False) c.inside, c.after⟩
    (by rw [contractCalls_eq]; exact listed) outside

end Blanc.V4.Headline
