import Blanc.Uniswap.V4.Proof.WithdrawalPaysFees
import Blanc.Uniswap.V4.Proof.ConductGivesUndisturbedLanding
import Blanc.Uniswap.V4.Proof.IntegrityCodeStays
import Blanc.Uniswap.V4.Proof.IntegrityDelegates
import Blanc.Chain.DidCallSites
import Blanc.Uniswap.V4.Proof.RulesOverMoves

/-!
# No liquidity call on the position before the withdrawal's removal

The second clause of `PaidFromReading` (`v4_withdrawal_pays_headline`): among the moments from the
reading to the withdrawal's removal, none is a liquidity call on the position (`Undisturbed`).
`undisturbed_landing` (`Proof/ConductGivesUndisturbedLanding.lean`) covers the moments before the
transaction. This file covers those in what the transaction's call did and kept, before the
removal: each liquidity call on the position there is the removal itself, so none comes before the
removal's first place among the moments.

A liquidity call on the position listed in what the call kept (`executionDid`) is either one the two
contracts' own code made (`ownCalls`), or one made inside a call to outside code
(`mem_ownCalls_or_outside`).

* **The two contracts' own**: a call to the manager the position manager's address sends was sent
  from a frame running the position manager's code (`posmSent_runsPosm`: as a `CALL` from the
  position manager, since the manager's code makes no `DELEGATECALL`), so it is one of the
  position manager's `modifyLiquidity` calls (`liquidityCallsIn`), which is the removal alone.
* **Inside an outside call**: the outside call is one of the attempt's (`outside_did_keeping`,
  `outside_executionDid_attempt`: what was kept is listed in what was tried), and inside it the
  salt carry, rebased at the call's start, observes every call (`outsideCrossS`,
  `attempt_outside_noSalt`): none is a `modifyLiquidity` with the position's number as salt.

So `undisturbed_before_removal`: `Undisturbed` up to the removal's first place, and
`paidFromReading_of_conduct`: `PaidFromReading` under the withdrawal-pays statement's premises.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-! ## 1. A call listed in what code did: the two contracts' own, or inside an outside call -/

/-- A call item of a list is among its calls. -/
theorem mem_callsAmong_of_mem {items : List Item} {made : Call} {inside : List Item} {after : World}
    (member : Item.call made inside after ∈ items) :
    (⟨made, inside, after⟩ : CallMade) ∈ callsAmong items :=
  List.mem_filterMap.mpr ⟨_, member, rfl⟩

open Classical in
/-- **Everything listed in what code did is one of the calls the two contracts made, or is inside
a call to outside code among them, or is an instruction.** -/
theorem mem_ownCalls_or_outside : ∀ (items : List Item) {x : Item}, x ∈ everywhere items →
    x ∈ ownCalls items ∨
      (∃ c ∈ callsAmong (ownCalls items), ¬ Lp.Ours c.call.message.context ∧
        x ∈ everywhere c.inside) ∨
      ∃ b, x = .step b
  | [], _, member => by
    rw [everywhere] at member
    cases member
  | .step b :: rest, x, member => by
    rw [everywhere] at member
    rcases List.mem_cons.mp member with rfl | member
    · exact .inr (.inr ⟨b, rfl⟩)
    rw [ownCalls]
    exact mem_ownCalls_or_outside rest member
  | .call m i a :: rest, x, member => by
    rw [everywhere] at member
    rw [callsAmong_ownCalls_call, ownCalls]
    rcases List.mem_cons.mp member with rfl | member
    · exact .inl List.mem_cons_self
    rcases List.mem_append.mp member with member | member
    · by_cases ours : Lp.Ours m.message.context
      · rw [ite_eq_left ours]
        rcases mem_ownCalls_or_outside i member with own | ⟨c, inC, out, seen⟩ | step
        · exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ own))
        · exact .inr (.inl ⟨c, List.mem_cons_of_mem _ (List.mem_append_left _ inC), out, seen⟩)
        · exact .inr (.inr step)
      · exact .inr (.inl ⟨⟨m, i, a⟩, List.mem_cons_self, ours, member⟩)
    · rcases mem_ownCalls_or_outside rest member with own | ⟨c, inC, out, seen⟩ | step
      · exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ own))
      · exact .inr (.inl ⟨c, List.mem_cons_of_mem _ (List.mem_append_right _ inC), out, seen⟩)
      · exact .inr (.inr step)
termination_by items => sizeOf items

/-! ## 2. What was kept inside an outside call is listed inside one of the attempt's -/

open Classical in
/-- **A call kept inside a call to outside code among the two contracts' calls of what a frame did
is listed, with the same call and world after, inside a call to outside code among the two
contracts' calls of what the frame tried**, read through `keeping` following the two contracts. -/
theorem outside_did_keeping {r : Frame.Running} {e : Frame.Run.End} (t : Frame.Run r e) :
    ∀ c ∈ callsAmong (ownCalls (did t)), ¬ Lp.Ours c.call.message.context →
      ∀ {made : Call} {inside : List Item} {after : World},
        Item.call made inside after ∈ everywhere c.inside →
        ∃ c' ∈ callsAmong (ownCalls (keeping Lp.Ours (tried t))),
          ¬ Lp.Ours c'.call.message.context ∧
            ∃ inside', Item.call made inside' after ∈ everywhere c'.inside := by
  induction t with
  | stop r =>
    intro c member
    rw [did, ownCalls] at member
    cases member
  | halt hs | callDoneEnd hs hen hres | callRanEnd hs hen child hres _ =>
    intro c member
    rw [did, callsAmong_ownCalls_step, ownCalls] at member
    cases member
  | @next r pc state e hs rest ih =>
    intro c member out made inside after seen
    rw [did, callsAmong_ownCalls_step] at member
    obtain ⟨c', mem', rest'⟩ := ih c member out seen
    refine ⟨c', ?_, rest'⟩
    rw [tried, keeping, callsAmong_ownCalls_step]
    exact mem'
  | @callDone r f pending pc result state e hs hen hres rest ih =>
    intro c member out made inside after seen
    rw [did, callsAmong_ownCalls_step, callsAmong_ownCalls_call] at member
    rw [tried, keeping, keeping, callsAmong_ownCalls_step, callsAmong_ownCalls_call]
    rcases List.mem_cons.mp member with rfl | member
    · rw [everywhere] at seen
      cases seen
    rcases List.mem_append.mp member with member | member
    · split at member <;> simp only [ownCalls, callsAmong, List.filterMap_nil, List.not_mem_nil] at member
    · obtain ⟨c', mem', rest'⟩ := ih c member out seen
      exact ⟨c', List.mem_cons_of_mem _ (List.mem_append_right _ mem'), rest'⟩
  | @callRan r f pending pc cr raw state e hs hen child hres rest ihChild ihRest =>
    intro c member out made inside after seen
    rw [did, callsAmong_ownCalls_step, callsAmong_ownCalls_call] at member
    rw [tried, keeping, keeping, callsAmong_ownCalls_step, callsAmong_ownCalls_call]
    rcases List.mem_cons.mp member with rfl | member
    · refine ⟨_, List.mem_cons_self, out, ?_⟩
      by_cases kept : succeeded (raw >>= settle f) = true
      · rw [ite_eq_left kept] at seen
        obtain ⟨inside', h'⟩ := did_call_mem_keeping child (fun _ => False) seen
        refine ⟨inside', ?_⟩
        rw [ite_eq_right out, ite_eq_left kept]
        exact h'
      · rw [ite_eq_right kept, everywhere] at seen
        cases seen
    rcases List.mem_append.mp member with member | member
    · by_cases ours : Lp.Ours f.message.context
      · rw [ite_eq_left ours] at member
        by_cases kept : succeeded (raw >>= settle f) = true
        · rw [ite_eq_left kept] at member
          obtain ⟨c', mem', rest'⟩ := ihChild c member out seen
          refine ⟨c', List.mem_cons_of_mem _ (List.mem_append_left _ ?_), rest'⟩
          rw [ite_eq_left ours, ite_eq_left ours]
          exact mem'
        · rw [ite_eq_right kept, ownCalls] at member
          cases member
      · rw [ite_eq_right ours] at member
        cases member
    · obtain ⟨c', mem', rest'⟩ := ihRest c member out seen
      exact ⟨c', List.mem_cons_of_mem _ (List.mem_append_right _ mem'), rest'⟩

open Classical in
/-- **The same, for the transaction's call**: what it kept (`executionDid`) and what it tried
(`attempt`). -/
theorem outside_executionDid_attempt (execution : TopLevel.Execution) :
    ∀ c ∈ callsAmong (ownCalls [executionDid execution]), ¬ Lp.Ours c.call.message.context →
      ∀ {made : Call} {inside : List Item} {after : World},
        Item.call made inside after ∈ everywhere c.inside →
        ∃ c' ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c'.call.message.context ∧
          ∃ inside', Item.call made inside' after ∈ everywhere c'.inside := by
  intro c member out made inside after seen
  unfold executionDid at member
  rw [callsAmong_ownCalls_call] at member
  unfold attempt CallMade.attempt topCall
  rw [callsAmong_ownCalls_call]
  rcases List.mem_cons.mp member with rfl | member
  · refine ⟨_, List.mem_cons_self, out, ?_⟩
    by_cases ok : succeeded execution.settled = true
    · rw [ite_eq_left ok] at seen
      exact did_call_mem_keeping execution.run Lp.Ours seen
    · rw [ite_eq_right ok, everywhere] at seen
      cases seen
  rcases List.mem_append.mp member with member | member
  · by_cases ours : Lp.Ours execution.frame.message.context
    · rw [ite_eq_left ours] at member
      by_cases ok : succeeded execution.settled = true
      · rw [ite_eq_left ok] at member
        obtain ⟨c', mem', rest'⟩ := outside_did_keeping execution.run c member out seen
        refine ⟨c', List.mem_cons_of_mem _ (List.mem_append_left _ ?_), rest'⟩
        rw [ite_eq_left ours]
        exact mem'
      · rw [ite_eq_right ok, ownCalls] at member
        cases member
    · rw [ite_eq_right ours] at member
      cases member
  · rw [ownCalls] at member
    cases member

/-! ## 3. Inside the attempt's outside calls, no liquidity call on the position -/

/-- **The crossing rule under the conduct premise, with the salt carry inside**: `outsideCrossW`'s
conclusion, and every call of what the child did observed by the salt carry rebased at the child's
start (`saltCarry`), as `outsideCrossK` does with the kept carry. -/
theorem outsideCrossS {hist : History} {run : List Item} {read : World} {t : U256}
    (rules : PosmFrameRules) (w1 : PosmTokenEntriesName) (w2 : PosmRequestsName)
    (unlockEntry : PosmUnlockEntry) (unlockForwards : PosmUnlockForwards)
    (codeRuns : PosmCodeRunsIn run) (callsBack : ManagerCallsBackToUnlocker run)
    (forwards : ManagerForwardsTo run) (exists_ : Lp.owner read t ≠ 0) (keyFiled : KeyFiled read t)
    (ownerApart : PosmSlotsApart hist read t (Lp.owner read t) run)
    (mgrApart : ManagerSlotsApart hist read t run) :
    OutsideCrossFX hist run read t (OutPremW hist read t run)
      (fun inside => ∀ x ∈ everywhere inside, NoSaltCall t x) := by
  intro G made after facts stored ctx start out finished ok listed prem wk
  refine ⟨outsideCrossW rules w1 w2 unlockEntry unlockForwards codeRuns callsBack forwards exists_
    keyFiled ownerApart mgrApart G made after facts stored ctx start out finished ok listed prem wk, ?_⟩
  obtain ⟨L, carryHyps, frm⟩ := outsideCarryW rules w1 w2 unlockEntry unlockForwards codeRuns callsBack
    forwards exists_ keyFiled ownerApart mgrApart G made after facts stored ctx out finished ok listed prem wk
  exact ((saltCarry carryHyps).frame G frm (integrityInvIn_read hist run G.start.state.world t)).2.2

/-- **Inside every outside call of the attempt, the salt carry observes every call**, under the
premises of `keptThroughout_of_conduct`: the request carry with the crossing rule `outsideCrossS`
(`attemptGoodX`). -/
theorem attempt_outside_noSalt {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      ∀ x ∈ everywhere c.inside, NoSaltCall held.t x := by
  obtain ⟨-, landed⟩ := keptLanding forks readEnds atRead sends isRun quiet noZero apart
  obtain ⟨-, runsSpan, -, callsBackSpan⟩ := spanCodeFacts forks readEnds sends isRun
  have fwdSpan := managerForwardsInSpan gasFigure hist freshAt posmFreshAt readAt held ask landing tx admitted
    execution forks readEnds sends isRun
  obtain ⟨existing, -, slotsRun⟩ := span_reading forks readEnds atRead apart.1
  have filed : KeyFiled read held.t := keyFiled_of_poolKey rfl existing.2.2
  let run : List Item := didSoFar landing ++ [attempt execution]
  have core : ReqCore hist run read held.t ask.deadline (removalActions held.pool held.t ask)
      (OutPremW hist read held.t run) :=
    ⟨posmFrameRules, posmRequestSpares, posmUnlockEntry, posmUnlockForwards, posmMulticallDelegates,
      posmCallsSelfOutsideRows, fwdSpan, callsBackSpan, runsSpan, existing.2.1, filed, slotsRun.2,
      removalActions_spare _ _ _,
      outsideCrossW posmFrameRules posm_token_entries_name posm_requests_name posmUnlockEntry
        posmUnlockForwards runsSpan callsBackSpan fwdSpan existing.2.1 filed slotsRun.2 slotsRun.1⟩
  have good := attemptGoodX sends isRun landed.codes core
    (outsideCrossS posmFrameRules posm_token_entries_name posm_requests_name posmUnlockEntry
      posmUnlockForwards runsSpan callsBackSpan fwdSpan existing.2.1 filed slotsRun.2 slotsRun.1)
    (by
      intro x member
      rw [everywhere] at member
      cases member)
    (Wk.of_inv landed.atStart)
    fun c inA out =>
      have callMem : Item.call c.call c.inside c.after ∈ everywhere [attempt execution] :=
        mem_everywhere_of_ownCalls _ (mem_of_callsAmong inA)
      have hit : c ∈ contractCalls [attempt execution] := by rwa [contractCalls_eq]
      ⟨quiet.2.2 c hit out, apart.2.2.2 c hit out,
        fun m i a mem => noZero.2 m i a (everywhere_inside _ callMem _ mem)⟩
  exact fun c member out => (good c member out).2

/-! ## 4. The two contracts' own liquidity calls on the position -/

/-- **A call to the manager that the position manager's address sends was sent from a frame
running the position manager's code**, among what a frame did whose frames all hold the position
manager's code: it is spawned at a node of a frame of the tree (`did_call_site`); a call sends as
its frame's account, or, a `DELEGATECALL`, as its frame's sender into its frame's account
(`step_spawn_callerRoute`); a `DELEGATECALL` into the manager's account would be made by the
manager's code, which makes none (`code_spine_safe`). -/
theorem posmSent_runsPosm {F : Frame.Run.Node} (facts : FrameEntryFacts F)
    (held : CodeHeldFrame Posm.addr Posm.code F) :
    ∀ made inside after, Item.call made inside after ∈ everywhere (did F.run) →
      made.message.context.recipient = manager → made.message.context.caller = Posm.addr →
      ∃ ctx, made.caller = some ctx ∧ Lp.RunsPosm ctx := by
  intro made inside after member recipient sender
  obtain ⟨G, w, sp, ⟨factsG, heldG⟩, hw, hsp, caller, message⟩ :=
    did_call_site (P := fun G => FrameEntryFacts G ∧ CodeHeldFrame Posm.addr Posm.code G)
      (fun run hP hw hs hen => ⟨hP.1.childAt hw run hs hen,
        CodeHeldFrame.child Posm.code_size_ne Posm.code_not_designator
          (posm_delegatesToSelfAs posmDelegatesToSelf) run hP.2 hw hs hen⟩)
      F ⟨facts, held⟩ made inside after member
  obtain ⟨pending, pc, hs⟩ := Blanc.Lift.nodeSpawn_step hsp
  have ctxW : w.start.context = G.start.context := spine_context G.run w hw
  obtain ⟨op, hop, route⟩ := step_spawn_callerRoute hs (by rw [ctxW]; exact factsG.noStateGas)
  rw [message] at recipient sender
  refine ⟨w.start.context, caller, ?_⟩
  rcases route with callerEq | ⟨hd, -, recipEq⟩
  · have posm : w.start.context.recipient = Posm.addr := callerEq.symm.trans sender
    refine ⟨posm, ?_⟩
    rw [ctxW] at posm ⊢
    exact heldG.executes posm
  · exfalso
    subst hd
    have mgr : G.start.context.recipient = manager := by
      rw [← ctxW, ← recipEq]
      exact recipient
    exact (code_spine_safe (a := manager) (code := managerCode) factsG.entered.pc factsG.executes w hw
      (by rw [ctxW]; exact mgr)).2.1 hop

/-- **The transaction's call starts with the entry facts, sent to the position manager.** -/
theorem execution_frameFacts {gasFigure : Lp.GasFigure} {hist : History} {held : Holding} {ask : Ask}
    {landing : BlockInProgress hist} {tx : Jaune.Transaction} {admitted : Transaction.Admitted}
    {execution : TopLevel.Execution} (sends : SendsAs gasFigure landing tx admitted held ask)
    (isRun : IsRunAs landing tx admitted execution) (codes : CodesAt landing.state) :
    FrameEntryFacts ⟨execution.running, execution.outcome, execution.run⟩ ∧
      execution.frame.message.context.recipient = Posm.addr := by
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨prep, f, prepares, entry⟩ := isRun
  obtain ⟨frameEq, -, -, -⟩ := Lp.entered_of_prepares sends.2.2.1 landing.gasLimit_lt prepares entry
  obtain ⟨-, recipient, -⟩ := Lp.prepare_frame_of_carries noGas sends.2.2.2.2.2.1
    sends.2.2.2.2.2.2.1 codes.1 prepares
  refine ⟨?_, by rw [frameEq]; exact recipient⟩
  obtain ⟨hp, refund, framed⟩ := prepares
  exact (execution_rootEntry sends.2.2.1 ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩).facts
    (transactionStart_rootCode noGas codes.2 hp framed entry).1

/-! ## 5. Every liquidity call on the position in what the transaction kept is the removal -/

open Classical in
/-- **Every liquidity call on the position among the operations on a pool in what the transaction's
call kept is the withdrawal's removal**, under the premises of `keptThroughout_of_conduct`: one
the two contracts made is one of the position manager's `modifyLiquidity` calls
(`posmSent_runsPosm`), which are the removal alone (`only`); one made inside an outside call is
observed by the salt carry (`outside_executionDid_attempt`, `attempt_outside_noSalt`). -/
theorem liquidityCall_in_tx_is_removal {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) {removal : PoolOp}
    (only : liquidityCallsIn (executionDid execution) = [⟨removal.call, removal.inside, removal.after⟩])
    {key : PoolKey} {op : PoolOp} (member : op ∈ opsAmong [executionDid execution] key)
    (liquidityCall : op.IsLiquidityCallOn (Lp.position read held.t)) : op = removal := by
  obtain ⟨seen, isOp⟩ := mem_opsOf.mp (show op ∈ opsOf key [executionDid execution] from member)
  have toManager : op.call.message.context.recipient = manager := by
    unfold isOpOn at isOp
    exact beq_iff_eq.mp (of_decide_eq_true isOp).1
  have fromPosm : op.call.message.context.caller = Posm.addr := congrArg Pos.owner liquidityCall.2
  rcases mem_ownCalls_or_outside _ seen with own | ⟨c, inC, out, inside⟩ | ⟨b, eq⟩
  · obtain ⟨-, landed⟩ := keptLanding forks readEnds atRead sends isRun quiet noZero apart
    obtain ⟨facts, rootRecipient⟩ := execution_frameFacts sends isRun landed.codes
    have heldRoot := execution_posmHeld sends.2.2.1 landed.codes.1 isRun
    have role : ByPosmToManager selModifyLiquidity op.call := by
      refine ⟨?_, toManager, liquidityCall.1⟩
      unfold executionDid at seen
      rw [everywhere, everywhere, List.append_nil] at seen
      rcases List.mem_cons.mp seen with root | inDid
      · exfalso
        injection root with callEq
        rw [callEq] at toManager
        exact CarryFrm.manager_ne_posm (toManager.symm.trans rootRecipient)
      · by_cases ok : succeeded execution.settled = true
        · rw [ite_eq_left ok] at inDid
          exact posmSent_runsPosm facts heldRoot _ _ _ inDid toManager fromPosm
        · rw [ite_eq_right ok, everywhere] at inDid
          cases inDid
    have listed : (⟨op.call, op.inside, op.after⟩ : CallMade) ∈ liquidityCallsIn (executionDid execution) :=
      by
        rw [liquidityCallsIn, contractCalls_eq]
        exact List.mem_filter.mpr ⟨mem_callsAmong_of_mem own, decide_eq_true role⟩
    rw [only, List.mem_singleton] at listed
    rcases op with ⟨opCall, opInside, opAfter⟩
    rcases removal with ⟨rCall, rInside, rAfter⟩
    simp only [CallMade.mk.injEq] at listed
    obtain ⟨rfl, rfl, rfl⟩ := listed
    rfl
  · obtain ⟨c', inC', out', inside', seen'⟩ := outside_executionDid_attempt execution c inC out inside
    have observed := attempt_outside_noSalt forks readEnds atRead sends isRun quiet noZero apart c' inC'
      out' _ seen'
    exact absurd liquidityCall (not_liquidityCall_of_noSalt observed isOp)
  · cases eq

/-! ## 6. `Undisturbed` up to the removal's first place -/

/-- **No liquidity call on the position among the moments from the reading to the withdrawal's
removal**, when `count` is the removal's first place after the reading (`first`): before the
transaction by `undisturbed_landing`; in it, each liquidity call on the position is the removal
(`liquidityCall_in_tx_is_removal`), which comes no earlier than its first place. -/
theorem undisturbed_before_removal {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (quiet : OwnersSideQuietThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) {removal : PoolOp}
    (only : liquidityCallsIn (executionDid execution) = [⟨removal.call, removal.inside, removal.after⟩])
    {count : Nat}
    (first : ∀ k < count, (momentsThrough hist held.pool freshAt landing execution)[
      blockEndPlace hist held.pool freshAt readAt + k]? ≠ some (.op removal)) :
    Undisturbed (momentsThrough hist held.pool freshAt landing execution) (Lp.position read held.t)
      (blockEndPlace hist held.pool freshAt readAt) count := by
  obtain ⟨⟨⟨-, -⟩, le, -⟩, ⟨inHist, -⟩, -⟩ := id readEnds
  have split : momentsThrough hist held.pool freshAt landing execution =
      (momentsOnPool hist held.pool freshAt ++ (opsAmong (didSoFar landing) held.pool).map Moment.op) ++
        (opsAmong [executionDid execution] held.pool).map Moment.op := by
    unfold momentsThrough
    show momentsOnPool hist held.pool freshAt ++
        (opsOf held.pool (didSoFar landing ++ [executionDid execution])).map Moment.op =
      (momentsOnPool hist held.pool freshAt ++ (opsOf held.pool (didSoFar landing)).map Moment.op) ++
        (opsOf held.pool [executionDid execution]).map Moment.op
    rw [opsOf_append, List.map_append, List.append_assoc]
  have atPlace := momentsOnPool_blockEndPlace hist held.pool freshAt readAt le inHist
  have placeLt := (List.getElem?_eq_some_iff.mp atPlace).1
  rw [split] at first ⊢
  refine undisturbed_append
    (undisturbed_landing forks readEnds atRead sends isRun quiet noZero apart held.pool _) ?_
  intro between op _ lt at_ liquidityCall
  have member : op ∈ opsAmong [executionDid execution] held.pool := by
    obtain ⟨moment, mem, eq⟩ := List.mem_map.mp (List.mem_of_getElem? at_)
    cases eq
    exact mem
  have isRemoval := liquidityCall_in_tx_is_removal forks readEnds atRead sends isRun quiet noZero apart
    only member liquidityCall
  subst isRemoval
  generalize hA : (momentsOnPool hist held.pool freshAt ++
      (opsAmong (didSoFar landing) held.pool).map Moment.op) = A at first lt
  have lengthA : (momentsOnPool hist held.pool freshAt).length ≤ A.length := by
    rw [← hA, List.length_append]
    omega
  apply first (A.length + between - blockEndPlace hist held.pool freshAt readAt) (by omega)
  rw [List.getElem?_append_right (by omega),
    show blockEndPlace hist held.pool freshAt readAt +
      (A.length + between - blockEndPlace hist held.pool freshAt readAt) - A.length = between by omega]
  exact at_

end Blanc.V4.Proof
