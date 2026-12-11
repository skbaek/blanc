import Blanc.Chain.CallsWithin
import Blanc.Uniswap.V4.Proof.IntegrityCodeStays
import Blanc.Uniswap.V4.Proof.CallTriedFrame

/-!
# The code facts over everything the next transaction tried

Goal `blanc-uniswap-line-v1`, the per-call layer, part 2. The four facts of the two contracts' code
that integrity's carry reads of a list of items — the position manager's code held where each call
starts (`PosmCodeHeldIn`) and run by each call that runs as it (`PosmCodeRunsIn`), the manager's
`unlockCallback` sent only to the sender of the `unlock` it serves (`ManagerCallsBackToUnlocker`)
and its forwarding (`ManagerForwardsTo`) — hold over what the block in progress did and
everything **any** next transaction tried (`didSoFar landing ++ [allTried execution]`), failed
calls' insides included, from the two contracts in place alone (`*_allTried`).

The span statements (`PosmCodeHeldInSpanStatement` and the rest) read
`didSoFar landing ++ [attempt execution]` for the owner's withdrawal (`SendsAs`), but use of it only
the block's admission; their list is within this one (`attempt_within_allTried`). So is a tried
call's hash list (`callHashed_within_allTried`), and the four facts carry to a list within
(`*.of_within`), which gives them over `callHashed landing c` for every call `c` tried in the next
transaction (`*_callHashed`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## Lists within what the transaction tried -/

/-- **What had been done before a call tried in a list is within what had been done before the
list and the list itself.** -/
theorem callsTried_before_within :
    ∀ (done items : List Item) {c : CallTried}, c ∈ callsTried done items →
      CallsWithin c.before (done ++ items)
  | _, [], _, member => by
    rw [callsTried] at member
    cases member
  | done, .step before :: rest, _, member => by
    rw [callsTried] at member
    have h := callsTried_before_within _ rest member
    rw [List.append_assoc, List.singleton_append] at h
    exact h
  | done, .call made inside after :: rest, c, member => by
    rw [callsTried] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact callsWithin_append_left _ _
    rcases List.mem_append.mp member with member | member
    · have insideWithin : CallsWithin inside (.call made inside after :: rest) :=
        fun _ i _ seen => ⟨i, by rw [everywhere]; exact List.mem_cons_of_mem _ (List.mem_append_left _ seen)⟩
      exact (callsTried_before_within _ inside member).trans
        ((CallsWithin.refl done).append_both insideWithin)
    · have h := callsTried_before_within _ rest member
      rw [List.append_assoc] at h
      have kept : CallsWithin (if succeeded made.result then keeping (fun _ => False) inside else [])
          inside := by
        by_cases hs : succeeded made.result = true
        · rw [ite_eq_left hs]
          exact callsWithin_keeping _ inside
        · rw [ite_eq_right hs]
          intro _ _ _ seen
          rw [everywhere] at seen
          cases seen
      exact h.trans ((CallsWithin.refl done).append_both
        ((callsWithin_call kept).append_both (CallsWithin.refl rest)))
termination_by _ items => sizeOf items

/-- **What a call tried, as the premises read it, is within what it tried.** -/
theorem attempt_within (c : CallMade) :
    CallsWithin [c.attempt] [Item.call c.call c.inside c.after] :=
  callsWithin_call (callsWithin_keeping Lp.Ours c.inside)

/-- **The transaction statement's list is within everything the transaction tried.** -/
theorem attempt_within_allTried {hist : History} (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) :
    CallsWithin (didSoFar landing ++ [attempt execution]) (didSoFar landing ++ [allTried execution]) :=
  (CallsWithin.refl _).append_both (attempt_within (ownCall execution).made)

/-- **A tried call's hash list is within everything the transaction tried.** -/
theorem callHashed_within_allTried {hist : History} (landing : BlockInProgress hist)
    (execution : TopLevel.Execution) {c : CallTried} (member : c ∈ callsTried [] [allTried execution]) :
    CallsWithin (callHashed landing c) (didSoFar landing ++ [allTried execution]) := by
  unfold callHashed
  rw [List.append_assoc]
  refine (CallsWithin.refl _).append_both (CallsWithin.append ?_ ?_)
  · exact callsTried_before_within [] [allTried execution] member
  · exact (attempt_within c.made).trans
      (callsWithin_of_mem_everywhere (mem_everywhere_of_callsTried [] [allTried execution] member))

/-! ## The four facts carry to a list within -/

theorem PosmCodeHeldIn.of_within {xs ys : List Item} (within : CallsWithin xs ys)
    (held : PosmCodeHeldIn ys) : PosmCodeHeldIn xs :=
  within.forall (Q := fun made _ => made.start.state.getCode Posm.addr = Posm.code) held

theorem PosmCodeRunsIn.of_within {xs ys : List Item} (within : CallsWithin xs ys)
    (runs : PosmCodeRunsIn ys) : PosmCodeRunsIn xs :=
  within.forall
    (Q := fun made _ => made.message.context.recipient = Posm.addr → made.message.context.code = Posm.code)
    runs

theorem ManagerCallsBackToUnlocker.of_within {xs ys : List Item} (within : CallsWithin xs ys)
    (callsBack : ManagerCallsBackToUnlocker ys) : ManagerCallsBackToUnlocker xs :=
  within.forall (Q := fun made _ => ∀ ctx : CallContext,
    made.caller = some ctx → ctx.recipient = manager → ctx.code = managerCode →
    calldataSelector made.message.context.calldata = selCallbackEntry →
    calldataSelector ctx.calldata = selUnlockSent ∧ made.message.context.recipient = ctx.caller)
    callsBack

theorem ManagerForwardsTo.of_within {xs ys : List Item} (within : CallsWithin xs ys)
    (forwards : ManagerForwardsTo ys) : ManagerForwardsTo xs :=
  within.forall (Q := fun made _ => ∀ ctx : CallContext,
    made.caller = some ctx → ctx.recipient = manager → ctx.code = managerCode →
    (∀ acts, ctx.calldata = unlockRequest acts →
        calldataSelector made.message.context.calldata = selCallbackEntry →
        made.message.context.calldata = callbackRequest acts) ∧
    (made.message.context.recipient = Posm.addr →
        calldataSelector made.message.context.calldata = selCallbackEntry ∨
        calldataSelector made.message.context.calldata ∉
          rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h))
    forwards

/-! ## Entry facts of the block's top-level calls and of the transaction's -/

/-- **What a top-level call did, for a statement of calls that holds of a call with no caller and
of every call listed in what a frame did.** -/
theorem executionDid_forall {root : TopLevel.Execution} {Q : Call → Prop}
    (noCaller : ∀ made : Call, made.caller = none → Q made)
    (inner : ∀ made inside after, Item.call made inside after ∈ everywhere (did root.run) → Q made) :
    ∀ made inside after, Item.call made inside after ∈ everywhere [executionDid root] → Q made := by
  intro made inside after hm
  simp only [executionDid, everywhere, List.append_nil] at hm
  rcases List.mem_cons.mp hm with h | hin
  · cases h
    exact noCaller _ rfl
  · by_cases hsucc : succeeded root.settled = true
    · rw [ite_eq_left hsucc] at hin
      exact inner made inside after hin
    · rw [ite_eq_right hsucc, everywhere] at hin
      cases hin

/-- **The block's top-level calls so far start with the manager's entry facts.** -/
theorem landing_rootFacts {hist : History} (forks : UnderManagerForks hist) {freshAt : Nat}
    (fresh : FreshAtBlockEnd hist freshAt) (landing : BlockInProgress hist) :
    ∀ root ∈ landing.pre.executions ++ landing.txs.executions,
      FrameEntryFacts ⟨root.running, root.outcome, root.run⟩ := by
  have rootsCode := (landing_rootCode forks fresh landing).2
  exact fun root member => (landing_rootsOK landing root member).facts (rootsCode root member)

/-- **The transaction's own frame starts with the manager's entry facts.** -/
theorem execution_rootFacts {hist : History} (forks : UnderManagerForks hist) {freshAt : Nat}
    (fresh : FreshAtBlockEnd hist freshAt) {landing : BlockInProgress hist} {tx : Jaune.Transaction}
    {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    (admits : AdmittedNext landing tx admitted) (run : IsRunAs landing tx admitted execution) :
    FrameEntryFacts ⟨execution.running, execution.outcome, execution.run⟩ := by
  have landingCode := (landing_rootCode forks fresh landing).1
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩ := run
  exact (execution_rootEntry admits ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩).facts
    (transactionStart_rootCode noGas landingCode hp framed entry).1

/-! ## The four facts over everything the transaction tried -/

/-- **C1a over everything the next transaction tried.** -/
theorem posmCodeHeldIn_allTried {hist : History} {freshAt posmFreshAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} (admits : AdmittedNext landing tx admitted)
    (run : IsRunAs landing tx admitted execution) :
    PosmCodeHeldIn (didSoFar landing ++ [allTried execution]) := by
  obtain ⟨landingCode, rootsCode⟩ := posmLanding_rootCode forks placed.2 landing
  intro made inside after hm
  rcases mem_everywhere_append.mp hm with inSoFar | inAll
  · obtain ⟨root, member, inRoot⟩ := mem_everywhere_executions inSoFar
    exact root_call_start_code Posm.code_size_ne (rootsCode root member).entry made inside after inRoot
  · have entryCode := (execution_posmHeld admits landingCode run).stored
    rw [allTried, everywhere, everywhere, List.append_nil] at inAll
    rcases List.mem_cons.mp inAll with h | inTried
    · cases h
      exact entryCode
    · exact tried_call_start_code Posm.code_size_ne execution.run entryCode made inside after inTried

/-- **C1 over everything the next transaction tried.** -/
theorem posmCodeRunsIn_allTried (dts : PosmDelegatesToSelf) {hist : History} {freshAt posmFreshAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} (admits : AdmittedNext landing tx admitted)
    (run : IsRunAs landing tx admitted execution) :
    PosmCodeRunsIn (didSoFar landing ++ [allTried execution]) := by
  have dts' := posm_delegatesToSelfAs dts
  obtain ⟨landingCode, rootsCode⟩ := posmLanding_rootCode forks placed.2 landing
  have entries := landing_rootsOK landing
  intro made inside after hm
  rcases mem_everywhere_append.mp hm with inSoFar | inAll
  · obtain ⟨root, member, inRoot⟩ := mem_everywhere_executions inSoFar
    have code := rootsCode root member
    exact root_calls_code Posm.code_size_ne Posm.code_not_designator dts'
      ⟨code.entry, code.executes, (entries root member).entered, code.noStateGas⟩ made inside after inRoot
  · have held := execution_posmHeld admits landingCode run
    rw [allTried, everywhere, everywhere, List.append_nil] at inAll
    rcases List.mem_cons.mp inAll with here | inTried
    · cases here
      intro recipient
      change execution.frame.message.context.code = Posm.code
      rw [← execution_context]
      exact held.executes (by rw [execution_context]; exact recipient)
    · exact held.tried_calls_code Posm.code_size_ne Posm.code_not_designator dts' made inside after inTried

/-- **C3a over everything the next transaction tried.** -/
theorem managerCallsBackToUnlocker_allTried {hist : History} {freshAt posmFreshAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} (admits : AdmittedNext landing tx admitted)
    (run : IsRunAs landing tx admitted execution) :
    ManagerCallsBackToUnlocker (didSoFar landing ++ [allTried execution]) := by
  have rootFacts := landing_rootFacts forks placed.1 landing
  have executionFacts := execution_rootFacts forks placed.1 admits run
  intro made inside after hm
  rcases mem_everywhere_append.mp hm with inSoFar | inAll
  · obtain ⟨root, member, inRoot⟩ := mem_everywhere_executions inSoFar
    exact executionDid_forall (fun _ none ctx hc => by rw [none] at hc; cases hc)
      (frame_callsBackToUnlocker (rootFacts root member)) made inside after inRoot
  · rw [allTried, everywhere, everywhere, List.append_nil] at inAll
    rcases List.mem_cons.mp inAll with h | inTried
    · cases h
      intro ctx hc
      cases hc
    · exact frame_triedCallsBackToUnlocker executionFacts made inside after inTried

/-- **H-fwd over everything the next transaction tried.** -/
theorem managerForwardsTo_allTried {hist : History} {freshAt posmFreshAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} (admits : AdmittedNext landing tx admitted)
    (run : IsRunAs landing tx admitted execution) :
    ManagerForwardsTo (didSoFar landing ++ [allTried execution]) := by
  have rootFacts := landing_rootFacts forks placed.1 landing
  have executionFacts := execution_rootFacts forks placed.1 admits run
  intro made inside after hm
  rcases mem_everywhere_append.mp hm with inSoFar | inAll
  · obtain ⟨root, member, inRoot⟩ := mem_everywhere_executions inSoFar
    exact executionDid_forall (fun _ none ctx hc => by rw [none] at hc; cases hc)
      (frame_didForwards (rootFacts root member)) made inside after inRoot
  · rw [allTried, everywhere, everywhere, List.append_nil] at inAll
    rcases List.mem_cons.mp inAll with h | inTried
    · cases h
      intro ctx hc
      cases hc
    · exact frame_triedForwards executionFacts made inside after inTried

/-! ## Over a tried call's hash list -/

/-- **C1a over a tried call's hash list.** -/
theorem posmCodeHeldIn_callHashed {hist : History} {freshAt posmFreshAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (triedIn : TriedInNext landing tx admitted execution c) :
    PosmCodeHeldIn (callHashed landing c) :=
  (posmCodeHeldIn_allTried forks placed triedIn.1 triedIn.2.1).of_within
    (callHashed_within_allTried landing execution triedIn.2.2)

/-- **C1 over a tried call's hash list.** -/
theorem posmCodeRunsIn_callHashed (dts : PosmDelegatesToSelf) {hist : History} {freshAt posmFreshAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (triedIn : TriedInNext landing tx admitted execution c) :
    PosmCodeRunsIn (callHashed landing c) :=
  (posmCodeRunsIn_allTried dts forks placed triedIn.1 triedIn.2.1).of_within
    (callHashed_within_allTried landing execution triedIn.2.2)

/-- **C3a over a tried call's hash list.** -/
theorem managerCallsBackToUnlocker_callHashed {hist : History} {freshAt posmFreshAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (triedIn : TriedInNext landing tx admitted execution c) :
    ManagerCallsBackToUnlocker (callHashed landing c) :=
  (managerCallsBackToUnlocker_allTried forks placed triedIn.1 triedIn.2.1).of_within
    (callHashed_within_allTried landing execution triedIn.2.2)

/-- **H-fwd over a tried call's hash list.** -/
theorem managerForwardsTo_callHashed {hist : History} {freshAt posmFreshAt : Nat}
    (forks : UnderManagerForks hist) (placed : ContractsInPlace hist freshAt posmFreshAt)
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} {c : CallTried} (triedIn : TriedInNext landing tx admitted execution c) :
    ManagerForwardsTo (callHashed landing c) :=
  (managerForwardsTo_allTried forks placed triedIn.1 triedIn.2.1).of_within
    (callHashed_within_allTried landing execution triedIn.2.2)

end Blanc.V4.Proof
