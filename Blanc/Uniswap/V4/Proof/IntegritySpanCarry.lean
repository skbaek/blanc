import Blanc.Uniswap.V4.Proof.IntegritySpanRequestCarry
import Blanc.Uniswap.V4.Proof.IntegrityManagerForwards

/-!
# The companion's carry over the span (C2, unit U6, part 3)

Goal `blanc-uniswap-line-v1`, C2 unit U6, part 3. The transaction's own call is a request frame
(`ReqFrm`): it runs the position manager's code with the removal, or with the bundle of the
unsubscribe call and the removal, and what it tried is the attempt's inside. The request carry
(`requestCarry`), with the crossing rule `outsideCross` and H-fwd (`managerForwardsInSpan`), makes
every outside call of the attempt `Good` (`spanGood`): nobody new may act inside it, whoever may act
there leaves the position the same, and across it the position is the same
(`outsideCall_samePosition`). With part 1 (`spanLanding`) that is `SpanCarryStatement`
(`spanCarry`).

`ownCalls` follows every call to the two contracts, so the outside calls inside `multicall`'s legs
(the unsubscribe frame's notification of the subscriber, the removal's payments) and inside the
manager's callbacks are among those covered.
-/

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

/-- **Every outside call of the attempt is `Good`, with `Extra` of its inside**: the transaction's
own call is a request frame, and the request carry (`requestCarryX`) runs from `Wk` where its code
starts, under the premises `Prem` of each outside call of the attempt. -/
theorem attemptGoodX {Prem : CallMade → Prop} {Extra : List Item → Prop} {gasFigure : Lp.GasFigure}
    {hist : History} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (sends : SendsAs gasFigure landing tx admitted held ask)
    (isRun : IsRunAs landing tx admitted execution) (codes : CodesAt landing.state)
    (core : ReqCore hist (didSoFar landing ++ [attempt execution]) read held.t ask.deadline
      (removalActions held.pool held.t ask) Prem)
    (cross : OutsideCrossFX hist (didSoFar landing ++ [attempt execution]) read held.t Prem Extra)
    (extraNil : Extra [])
    (atStart : Wk hist (didSoFar landing ++ [attempt execution]) read held.t execution.running.state.world)
    (prem : ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context → Prem c) :
    ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      GoodAnd hist (didSoFar landing ++ [attempt execution]) read held.t Extra c := by
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨prep, f, prepares, entry⟩ := isRun
  obtain ⟨frameEq, -, ctxEq, -⟩ := Lp.entered_of_prepares sends.2.2.1 landing.gasLimit_lt prepares entry
  obtain ⟨-, recipient, calldata, code, -⟩ := Lp.prepare_frame_of_carries noGas sends.2.2.2.2.2.1
    sends.2.2.2.2.2.2.1 codes.1 prepares
  have facts : FrameEntryFacts ⟨execution.running, execution.outcome, execution.run⟩ := by
    obtain ⟨hp, refund, framed⟩ := prepares
    exact (execution_rootEntry sends.2.2.1 ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩).facts
      (transactionStart_rootCode noGas codes.2 hp framed entry).1
  have stored : execution.running.state.world.state.getCode Posm.addr = Posm.code := by
    obtain ⟨hp, refund, framed⟩ := prepares
    obtain ⟨inputOK, inputBlock, codeAtInput⟩ := transaction_prepare_code Posm.code_size_ne codes.1 hp
    have inputNoGas : prep.input.message.context.block.rules.stateGas = none := by
      rw [inputBlock]
      exact noGas
    obtain ⟨atCheckpoint, -, depositOther, -⟩ := prepare_code_noStateGas Posm.code_size_ne
      Posm.code_not_designator inputNoGas inputOK codeAtInput framed
    obtain ⟨running, entry', rfl⟩ := Frame.topLevelExecution?_eq_some entry
    exact enterWith_keeps_code Posm.code_size_ne atCheckpoint depositOther entry'
  have rootOurs : Lp.Ours (ownCall execution).made.call.message.context := by
    change Lp.Ours execution.frame.message.context
    rw [frameEq]
    exact .inr ⟨recipient, code⟩
  have rootCtx : execution.running.context = f.message.context := ctxEq
  let run : List Item := didSoFar landing ++ [attempt execution]
  have inAttempt : ∀ c ∈ callsAmong (ownCalls (keeping Lp.Ours (tried execution.run))),
      c ∈ callsAmong (ownCalls [attempt execution]) := by
    intro c member
    rw [attempt, CallMade.attempt, ownCalls_call]
    refine List.mem_cons_of_mem _ (List.mem_append_left _ ?_)
    rw [ite_eq_left rootOurs]
    exact member
  have frm : ReqFrm run held.t ask.deadline (removalActions held.pool held.t ask) Prem
      ⟨execution.running, execution.outcome, execution.run⟩ := by
    refine ⟨facts, stored, ?_, fun _ => ?_, fun mgr => ?_, ?_, ?_⟩
    · change Lp.Ours execution.running.context
      rw [rootCtx]
      exact .inr ⟨recipient, code⟩
    · unfold PosmTreeClass
      change execution.running.context.calldata = _ ∨ execution.running.context.calldata = _ ∨
        execution.running.context.calldata = _ ∨ execution.running.context.calldata = _ ∨
        entrySelector _ ∉ allRows
      rw [rootCtx, calldata]
      unfold requestOf
      rw [removalCallWith_eq_actionsRequest]
      by_cases sub : held.subscribed = true
      · rw [ite_eq_left sub]
        exact .inr (.inr (.inl rfl))
      · rw [ite_eq_right sub]
        exact .inl rfl
    · change execution.running.context.recipient = manager at mgr
      rw [rootCtx, recipient] at mgr
      exact absurd mgr.symm CarryFrm.manager_ne_posm
    · intro x member
      refine mem_everywhere_append.mpr (.inr ?_)
      rw [attempt, CallMade.attempt, everywhere, everywhere, List.append_nil]
      exact List.mem_cons_of_mem _ member
    · intro c member out
      exact prem c (inAttempt c member) out
  have carried := (requestCarryX core cross extraNil _ frm atStart).2
  intro c member out
  rw [attempt, CallMade.attempt, ownCalls_call] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact absurd rootOurs out
  rcases List.mem_append.mp member with member | member
  · rw [ite_eq_left rootOurs] at member
    exact carried c member out
  · rw [ownCalls] at member
    cases member

/-- **Every outside call of the attempt is `Good`**, under the companion's premises up to the
attempt, the walk facts (F1, H-unlock, H-multi, F2) and H-fwd (`managerForwardsInSpan`). -/
theorem spanGood (unlockEntry : PosmUnlockEntry) (unlockForwards : PosmUnlockForwards)
    (multicall : PosmMulticallDelegates) (self : PosmCallsSelfOutsideRows) (rules : PosmFrameRules)
    (spares : PosmRequestSpares) {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (runs : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk))
    (runsSpan : PosmCodeRunsIn (didSoFar landing ++ [attempt execution]))
    (callsBack : ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk))
    (callsBackSpan : ManagerCallsBackToUnlocker (didSoFar landing ++ [attempt execution]))
    (filed : KeyFiled read held.t) (kept : KeptThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      Good hist (didSoFar landing ++ [attempt execution]) read held.t c := by
  have landed := spanLanding rules forks readEnds atRead isRun runs runsSpan callsBack callsBackSpan filed
    kept noZero apart
  obtain ⟨existing, -, slotsRun⟩ := span_reading forks readEnds atRead apart.1
  let run : List Item := didSoFar landing ++ [attempt execution]
  have fwd := managerForwardsInSpan gasFigure hist freshAt posmFreshAt readAt held ask landing tx admitted
    execution forks readEnds sends isRun
  have core : ReqCore hist run read held.t ask.deadline (removalActions held.pool held.t ask)
      (OutPrem hist read held.t run) :=
    ⟨rules, spares, unlockEntry, unlockForwards, multicall, self, fwd, callsBackSpan, runsSpan, existing.2.1,
      filed, slotsRun.2, removalActions_spare _ _ _,
      outsideCross rules runsSpan callsBackSpan existing.2.1 filed slotsRun.2 slotsRun.1⟩
  have good := attemptGoodX sends isRun landed.codes core core.cross.toX trivial (Wk.of_inv landed.atStart)
    fun c inA out =>
      have callMem : Item.call c.call c.inside c.after ∈ everywhere [attempt execution] :=
        mem_everywhere_of_ownCalls _ (mem_of_callsAmong inA)
      ⟨kept.1.2.2 c inA out, kept.2.2.2 c inA out, apart.2.2.2 c inA out,
        fun m i a mem => noZero.2 m i a (everywhere_inside _ callMem _ mem)⟩
  exact fun c member out => (good c member out).1

/-- **Across every outside call of the attempt the position is the same**, inside multicall's legs
and the request's callbacks included (`ownCalls` follows every call to the two contracts). -/
theorem outsideCall_samePosition (unlockEntry : PosmUnlockEntry) (unlockForwards : PosmUnlockForwards)
    (multicall : PosmMulticallDelegates) (self : PosmCallsSelfOutsideRows) (rules : PosmFrameRules)
    (spares : PosmRequestSpares) {gasFigure : Lp.GasFigure} {hist : History}
    {freshAt posmFreshAt readAt : Nat} {held : Holding} {ask : Ask} {landing : BlockInProgress hist}
    {tx : Jaune.Transaction} {admitted : Transaction.Admitted} {execution : TopLevel.Execution}
    {read : World} (forks : UnderManagerForks hist)
    (readEnds : ReadAtBlockEnds hist freshAt posmFreshAt readAt held) (atRead : AtBlockEnd hist readAt read)
    (sends : SendsAs gasFigure landing tx admitted held ask) (isRun : IsRunAs landing tx admitted execution)
    (runs : ∀ blk ∈ hist.runs.drop (posmFreshAt + 1), PosmCodeRunsIn (blockDid blk))
    (runsSpan : PosmCodeRunsIn (didSoFar landing ++ [attempt execution]))
    (callsBack : ∀ blk ∈ hist.runs.drop (freshAt + 1), ManagerCallsBackToUnlocker (blockDid blk))
    (callsBackSpan : ManagerCallsBackToUnlocker (didSoFar landing ++ [attempt execution]))
    (filed : KeyFiled read held.t) (kept : KeptThroughout hist readAt landing execution read held.t)
    (noZero : NoCallFromZeroThroughout hist readAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      SamePosition held.t c.call.start c.after :=
  fun c member out => (spanGood unlockEntry unlockForwards multicall self rules spares forks readEnds atRead
    sends isRun runs runsSpan callsBack callsBackSpan filed kept noZero apart c member out).2.2

/-- **U6, parts 2 and 3: the companion's carry over the span**, from the walk facts F1, H-unlock,
H-multi and F2 (H-fwd and C3a's span form are proved, `managerForwardsInSpan`; C3a enters as
`SpanCarryStatement`'s own premise). -/
theorem spanCarry (unlockEntry : PosmUnlockEntry) (unlockForwards : PosmUnlockForwards)
    (multicall : PosmMulticallDelegates) (self : PosmCallsSelfOutsideRows) : SpanCarryStatement := by
  intro rules spares gasFigure hist freshAt posmFreshAt readAt held ask landing tx admitted execution read
    forks readEnds atRead sends isRun runs runsSpan callsBack callsBackSpan filed kept noZeroFresh apart
  have noZero := NoCallFromZeroThroughout.of_le readEnds.1.2.2 noZeroFresh
  have landed := spanLanding rules forks readEnds atRead isRun runs runsSpan callsBack callsBackSpan filed
    kept noZero apart
  have good := spanGood unlockEntry unlockForwards multicall self rules spares forks readEnds atRead sends
    isRun runs runsSpan callsBack callsBackSpan filed kept noZero apart
  exact ⟨landed.atLanding.1.1, landed.atLanding.1.2.2,
    ⟨landed.blocks.nobody, landed.nobody, fun c member out => (good c member out).1⟩,
    ⟨landed.blocks.same, landed.same, fun c member out => (good c member out).2.1⟩⟩

end Blanc.V4.Proof
