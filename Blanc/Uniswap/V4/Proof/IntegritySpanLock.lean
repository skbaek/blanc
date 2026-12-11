import Blanc.Uniswap.V4.Proof.IntegritySpanCarry

/-!
# The lock word across the attempt's outside calls (C2, unit U6, part 3)

Goal `blanc-uniswap-line-v1`. Across every outside call of the attempt the position manager's lock
word is as it was where the call started (`outsideCall_lockKept`), so a call made with no request
under way returns with none (`outsideCall_noRequest`), the form `subscriberLock` consumes.

The calls are reached as the request carry reaches them: the transaction's own call and every frame
of the two contracts entered from it, kept or not (`LockFrm`). In every such frame `scope_lock`
returns the lock's holder as it was found to every call of the frame's spine (`LockKept`); entering
a call keeps the transient storage, and a call whose caller fails taking the reply resumes nowhere,
its item reading the call's own start for its end. A failed outside call needs nothing more: the
transient storage rolls back with it, and `LockKept` already speaks of every call, kept or failed.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **A frame the attempt reaches**: it has the entry facts and the position manager's code where
it starts, it runs one of the two contracts, and what it tried is listed in the span's run. -/
structure LockFrm (run : List Item) (F : Frame.Run.Node) : Prop where
  facts : FrameEntryFacts F
  posmStored : F.start.state.world.state.getCode Posm.addr = Posm.code
  ours : Lp.Ours F.start.context
  view : ViewIn run (tried F.run)

/-- Across the outside calls of a frame's items, the lock's holder is the same. -/
def LockIn (items : List Item) : Prop :=
  ∀ c ∈ callsAmong (ownCalls (keeping Lp.Ours items)), ¬ Lp.Ours c.call.message.context →
    locker c.call.start = locker c.after

section
variable {run : List Item} {F : Frame.Run.Node}

/-- A reached frame is in the scope of what it did. -/
theorem LockFrm.scope (frm : LockFrm run F) : ScopeFrame (did F.run) F := by
  refine ⟨frm.facts, frm.posmStored, fun recipient => ?_, fun _ seen => seen⟩
  rcases frm.ours with ⟨mgr, -⟩ | ⟨-, code⟩
  · exact absurd (mgr.symm.trans recipient) CarryFrm.manager_ne_posm
  · exact code

/-- The calls of a reached frame return the lock as they found it. -/
theorem LockFrm.lockKept (frm : LockFrm run F) (rules : PosmFrameRules) (runs : PosmCodeRunsIn run) :
    LockKept F := by
  have codeRuns : PosmCodeRunsIn (did F.run) := by
    intro made inside after member recipient
    obtain ⟨inside', listed⟩ := did_call_mem_keeping F.run Lp.Ours member
    exact runs made inside' after (frm.view _ listed) recipient
  exact lockKept_of_callsRestoreBy frm.scope.posmCodedStart (scope_lock rules codeRuns F frm.scope).2.1

theorem lockIn_nil : LockIn [] := by
  intro c member
  rw [keeping, ownCalls] at member
  exact (List.not_mem_nil member).elim

theorem LockIn.step {r : Frame.Running} {xs : List Item} (lock : LockIn xs) : LockIn (.step r :: xs) := by
  intro c member
  rw [keeping, ownCalls] at member
  exact lock c member

theorem LockIn.call {made : Call} {inside : List Item} {after : World} {xs : List Item}
    (here : ¬ Lp.Ours made.message.context → locker made.start = locker after)
    (inner : Lp.Ours made.message.context → LockIn inside) (rest : LockIn xs) :
    LockIn (.call made inside after :: xs) := by
  intro c member out
  rw [keeping_call, ownCalls_call] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact here out
  rcases List.mem_append.mp member with member | member
  · by_cases ours : Lp.Ours made.message.context
    · rw [ite_eq_left ours, innerView, ite_eq_left ours] at member
      exact inner ours c member out
    · rw [ite_eq_right ours] at member
      exact (List.not_mem_nil member).elim
  · exact rest c member out

/-- The world a called frame is entered in has the caller's transient storage. -/
theorem enteredWorld_tload {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (stepped : step r = .ok (.spawn f p pc)) (a : Address) (k : Nat) :
    tload a f.enteredWorld k = tload a r.state.world k := by
  have entered : f.enteredWorld.transientStorage = f.checkpoint.world.transientStorage := by
    unfold Frame.enteredWorld
    cases f.message.kind <;> rfl
  unfold tload
  rw [entered, (spawn_checkpoint_accounts stepped).1]

end

/-- **The lock carry.** In a reached frame, across every outside call that it, or a frame of the two
contracts it reaches, tried, the lock's holder is the same. -/
theorem lockCarry {run : List Item} (rules : PosmFrameRules) (runs : PosmCodeRunsIn run) :
    ∀ F, LockFrm run F → LockIn (tried F.run) := by
  suffices main : ∀ n : Frame.Run.Node, ∀ F i, LockFrm run F → (Frame.Run.spine F.run)[i]? = some n →
      ViewIn run (tried n.run) → LockIn (tried n.run) from
    fun F frm => main F F 0 frm (spine_zero_node F) frm.view
  intro n
  induction n using Frame.Run.Node.strongRec with
  | step n ih =>
  intro F i frm at_ view
  have member : n ∈ Frame.Run.spine F.run := List.mem_of_getElem? at_
  have kept := frm.lockKept rules runs
  have coded := frm.scope.posmCoded member
  rcases n with ⟨r, out, nrun⟩
  cases nrun with
  | halt stepped =>
    rw [tried]
    exact LockIn.step lockIn_nil
  | next stepped rest =>
    rw [tried] at view ⊢
    exact LockIn.step (ih ⟨_, out, rest⟩ (.single List.mem_cons_self) F (i + 1) frm
      (spine_succ_of_parentNext at_ rfl) view.of_step)
  | @callDone _ f pending pc result state _ stepped entered returned rest =>
    rw [tried] at view ⊢
    have restIH := ih ⟨_, out, rest⟩ (.single List.mem_cons_self) F (i + 1) frm
      (spine_succ_of_parentNext at_ rfl) view.of_step.of_call.2.2
    refine LockIn.step (LockIn.call (fun _ => ?_) (fun _ => lockIn_nil) restIH)
    have same := kept _ member rfl _ rfl
    unfold locker nodeWorldN at same
    unfold locker
    change wordAddr (tload Posm.addr f.enteredWorld Posm.lockSlot) =
      wordAddr (tload Posm.addr state.world Posm.lockSlot)
    rw [enteredWorld_tload stepped]
    exact same.symm
  | @callDoneEnd _ f pending pc result out' stepped entered returned =>
    rw [tried]
    exact LockIn.step (LockIn.call (fun _ => rfl) (fun _ => lockIn_nil) lockIn_nil)
  | @callRan _ f pending pc cr raw state _ stepped entered childRun returned rest =>
    rw [tried] at view ⊢
    have v1 := view.of_step.of_call
    have restIH := ih ⟨_, out, rest⟩ (.single (List.mem_cons_of_mem _ List.mem_cons_self)) F (i + 1) frm
      (spine_succ_of_parentNext at_ rfl) v1.2.2
    refine LockIn.step (LockIn.call (fun _ => ?_) (fun ours => ?_) restIH)
    · have same := kept _ member rfl _ rfl
      unfold locker nodeWorldN at same
      unfold locker
      change wordAddr (tload Posm.addr cr.state.world Posm.lockSlot) =
        wordAddr (tload Posm.addr state.world Posm.lockSlot)
      rw [(spawn_entry_words stepped entered coded).2.1]
      exact same.symm
    · have viewC : ViewIn run (tried childRun) := by
        have h := v1.2.1
        rw [innerView_ours _ ours] at h
        exact h
      have frmC : LockFrm run ⟨cr, raw, childRun⟩ := by
        refine ⟨frm.facts.childAt member childRun stepped entered, ?_, ?_, viewC⟩
        · change (cr.state.world.state.get Posm.addr).code = Posm.code
          rw [(enter_code stepped coded).1 cr entered]
          exact frm.scope.posmAt member
        · change Lp.Ours cr.context
          rw [Frame.enter_run_context entered]
          exact ours
      exact ih ⟨cr, raw, childRun⟩ (.single List.mem_cons_self) ⟨cr, raw, childRun⟩ 0 frmC
        (spine_zero_node _) viewC
  | @callRanEnd _ f pending pc cr raw out' stepped entered childRun returned =>
    rw [tried] at view ⊢
    have v1 := view.of_step.of_call
    refine LockIn.step (LockIn.call (fun _ => rfl) (fun ours => ?_) lockIn_nil)
    have viewC : ViewIn run (tried childRun) := by
      have h := v1.2.1
      rw [innerView_ours _ ours] at h
      exact h
    have frmC : LockFrm run ⟨cr, raw, childRun⟩ := by
      refine ⟨frm.facts.childAt member childRun stepped entered, ?_, ?_, viewC⟩
      · change (cr.state.world.state.get Posm.addr).code = Posm.code
        rw [(enter_code stepped coded).1 cr entered]
        exact frm.scope.posmAt member
      · change Lp.Ours cr.context
        rw [Frame.enter_run_context entered]
        exact ours
    exact ih ⟨cr, raw, childRun⟩ (.single List.mem_cons_self) ⟨cr, raw, childRun⟩ 0 frmC
      (spine_zero_node _) viewC

/-- **Across every outside call of the attempt the lock's holder is the same**, inside multicall's
legs and the request's callbacks included. -/
theorem outsideCall_lockKept (rules : PosmFrameRules) {gasFigure : Lp.GasFigure} {hist : History}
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
    (noZero : NoCallFromZeroThroughout hist posmFreshAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      locker c.call.start = locker c.after := by
  have landed := spanLanding rules forks readEnds atRead isRun runs runsSpan callsBack callsBackSpan filed
    kept noZero apart
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  obtain ⟨prep, f, prepares, entry⟩ := isRun
  obtain ⟨frameEq, -, ctxEq, -⟩ := Lp.entered_of_prepares sends.2.2.1 landing.gasLimit_lt prepares entry
  obtain ⟨-, recipient, -, code, -⟩ := Lp.prepare_frame_of_carries noGas sends.2.2.2.2.2.1
    sends.2.2.2.2.2.2.1 landed.codes.1 prepares
  have facts : FrameEntryFacts ⟨execution.running, execution.outcome, execution.run⟩ := by
    obtain ⟨hp, refund, framed⟩ := prepares
    exact (execution_rootEntry sends.2.2.1 ⟨prep, f, ⟨hp, refund, framed⟩, entry⟩).facts
      (transactionStart_rootCode noGas landed.codes.2 hp framed entry).1
  have stored : execution.running.state.world.state.getCode Posm.addr = Posm.code := by
    obtain ⟨hp, refund, framed⟩ := prepares
    obtain ⟨inputOK, inputBlock, codeAtInput⟩ := transaction_prepare_code Posm.code_size_ne landed.codes.1 hp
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
  have frm : LockFrm (didSoFar landing ++ [attempt execution])
      ⟨execution.running, execution.outcome, execution.run⟩ := by
    refine ⟨facts, stored, ?_, ?_⟩
    · change Lp.Ours execution.running.context
      rw [show execution.running.context = f.message.context from ctxEq]
      exact .inr ⟨recipient, code⟩
    · intro x member
      refine mem_everywhere_append.mpr (.inr ?_)
      rw [attempt, CallMade.attempt, everywhere, everywhere, List.append_nil]
      exact List.mem_cons_of_mem _ member
  have carried := lockCarry rules runsSpan _ frm
  intro c member out
  rw [attempt, CallMade.attempt, ownCalls_call] at member
  rcases List.mem_cons.mp member with rfl | member
  · exact absurd rootOurs out
  rcases List.mem_append.mp member with member | member
  · rw [ite_eq_left rootOurs] at member
    exact carried c member out
  · rw [ownCalls] at member
    cases member

/-- Worlds whose lock words hold the same address agree on `Lp.NoRequest`. -/
theorem Lp.noRequest_of_locker {w w' : World} (same : locker w = locker w') (none : Lp.NoRequest w) :
    Lp.NoRequest w' := by
  unfold locker wordAddr at same
  unfold Lp.NoRequest at none ⊢
  have eq := owner_toAddress_inj (o := bits (tload Posm.addr w Posm.lockSlot) 0 160)
    (o' := bits (tload Posm.addr w' Posm.lockSlot) 0 160) (Nat.mod_lt _ (Nat.two_pow_pos 160))
    (Nat.mod_lt _ (Nat.two_pow_pos 160)) same
  rw [← eq]
  exact none

/-- **An outside call of the attempt made with no request under way returns with none**: the lock
word's address is the same across it (`outsideCall_lockKept`). -/
theorem outsideCall_noRequest (_unlockEntry : PosmUnlockEntry) (_unlockForwards : PosmUnlockForwards)
    (_multicall : PosmMulticallDelegates) (_self : PosmCallsSelfOutsideRows) (rules : PosmFrameRules)
    (_spares : PosmRequestSpares) {gasFigure : Lp.GasFigure} {hist : History}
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
    (noZero : NoCallFromZeroThroughout hist posmFreshAt landing execution)
    (apart : SpanSlotsApart hist readAt landing execution held read) :
    ∀ c ∈ callsAmong (ownCalls [attempt execution]), ¬ Lp.Ours c.call.message.context →
      Lp.NoRequest c.call.start → Lp.NoRequest c.after :=
  fun c member out => Lp.noRequest_of_locker (outsideCall_lockKept rules forks readEnds atRead sends isRun
    runs runsSpan callsBack callsBackSpan filed kept noZero apart c member out)

end Blanc.V4.Proof
