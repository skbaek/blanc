import Blanc.Chain.SpinePrefixEdges
import Blanc.Lift.SpineStep
import Blanc.Composition.Uniswap.V4.Proof.IsolationNextId
import Blanc.Composition.Uniswap.V4.Proof.IntegrityHandlerRules
import Blanc.Composition.Uniswap.V4.Proof.AsAskedUnlockWalk

/-!
# `nextTokenId` from a request's start to the mint's first store (WP5, slot 8)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), part (i), the callback's stretch. In a frame
of the position manager entered with `unlockCallback` by the manager, while a nonzero holder holds
the lock, every kept call the frame makes runs a frame the untouched carry walks (`QuietFrm`): the
frame sends no `unlock` (`handlersSendNoUnlock`) and no `DELEGATECALL` (only `multicall` does), so
its children are sent by the position manager. So the calls keep `nextTokenId`
(`RanAt.nextId_kept_of_quiet`), and from the frame's start to a node `y` before which the frame
itself stores nothing to slot 8, `nextTokenId` stays (`callback_prefix_nextId`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

section
variable {L : List Item}

/-- **A call keeps `nextTokenId` if, kept, it runs a frame the carry walks**, made by a frame of
the scope: where the caller resumes, `nextTokenId` reads as where the call was made. -/
theorem _root_.Blanc.Chain.CallView.RanAt.nextId_kept_of_quiet (runs : PosmCodeRunsIn L)
    (callsBack : ManagerCallsBackToUnlocker L) (apart : PosmOwnApartIn L) {s : Address}
    (nonzero : s ≠ 0) {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) (scope : ScopeFrame L F)
    (quiet : succeeded c.made.result = true → QuietFrm L s c.childNode) :
    sload Posm.addr c.state.world Posm.nextTokenIdSlot =
      sload Posm.addr c.r.state.world Posm.nextTokenIdSlot := by
  have entry : sload Posm.addr c.cr.state.world Posm.nextTokenIdSlot =
      sload Posm.addr c.r.state.world Posm.nextTokenIdSlot :=
    (callRan_entry_words (n := c.node) rfl (scope.posmCoded c.node_mem)).1 _
  by_cases kept : succeeded c.made.result = true
  · obtain ⟨e, rawEq, keptA⟩ := c.returned_kept (scope.posmCoded c.node_mem) kept
    have finished : Frame.rawFinished c.raw = true :=
      Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)
    have below := ((nextIdCarry runs callsBack apart nonzero _).frame c.childNode (quiet kept) rfl).2.1
      e rawEq finished
    exact (keptA.sload_eq _).trans (below.trans entry)
  · obtain ⟨-, accounts⟩ := c.rollback_words (Bool.eq_false_iff.mpr kept)
    unfold sload
    rw [(accounts Posm.addr).1]

/-- **The kept calls of an `unlockCallback` frame run frames the carry walks.** For a frame of the
position manager in the scope entered with `unlockCallback`, entered with `s ≠ 0` holding the
lock: the child of every kept call it makes is a `QuietFrm` frame for `s`. -/
theorem callback_child_quiet (runs : PosmCodeRunsIn L) {s : Address} (nonzero : s ≠ 0)
    {F : Frame.Run.Node} (scope : ScopeFrame L F) (recipient : F.start.context.recipient = Posm.addr)
    (entry : entrySelector F = selCallbackEntry) (held : locker (nodeWorldN F) = s) {i : Nat}
    (c : RanAt F i) (kept : succeeded c.made.result = true) : QuietFrm L s c.childNode := by
  have frame := scope.posmFrame recipient
  have member := c.node_mem
  have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  have ctxP : c.r.context = F.start.context := spine_context F.run c.node member
  have noGas : c.r.context.block.rules.stateGas = none := by rw [ctxP]; exact scope.facts.noStateGas
  obtain ⟨op, hop, route⟩ := step_spawn_callerRoute c.stepped noGas
  rw [ctxP] at route
  have sender : c.f.message.context.caller = Posm.addr := by
    rcases route with callerEq | ⟨hd, -, -⟩
    · exact callerEq.trans recipient
    · subst hd
      have multi := (Blanc.Lift.UniswapV4.PositionManager.DelegateSite.delegatecall_entrySelector
        frame.code scope.facts.entered.pc scope.facts.entered.stack member hop).2
      exact absurd (entry.symm.trans multi) (by decide +kernel)
  have lockedAt : locker (nodeWorldN c.node) = s :=
    (locker_constant_of_noTStore (callback_noTStore entry frame)
      (lockKept_of_callsRestoreBy scope.posmCodedStart
        (scope_lock posmFrameRules runs F scope).2.1) c.node member).trans held
  have entered : locker (nodeWorldN c.childNode) = s := (c.locker_entered scope).trans lockedAt
  have senderC : senderOf c.childNode = Posm.addr := by
    change c.cr.context.caller = _
    rw [ctxChild]
    exact sender
  refine ⟨scope.child runs c kept, entered, ?_, fun _ _ => by rw [senderC]; exact CarryFrm.manager_ne_posm.symm,
    fun _ fromManager => absurd (senderC.symm.trans fromManager) CarryFrm.manager_ne_posm.symm,
    fun toManager sel _ => ?_⟩
  · change ¬ ShellCall c.cr.context
    rw [ctxChild]
    exact c.not_shell runs scope kept (by
      change locker c.cr.state.world ≠ 0
      rw [show locker c.cr.state.world = s from entered]
      exact nonzero)
  · have toManager' : c.f.message.context.recipient = manager := by
      rw [← ctxChild]
      exact toManager
    have sel' : calldataSelector c.f.message.context.calldata = selUnlockSent := by
      rw [← ctxChild]
      exact sel
    exact handlersSendNoUnlock F (.inr entry) frame (allStaticProtectedKept F)
      scope.facts.frameSized_core c.node _ member c.nodeSpawn toManager' sel'

/-- **From an `unlockCallback` frame's start to a node before which the frame stores nothing to
slot 8, `nextTokenId` stays.** For a frame of the position manager in the scope entered with
`unlockCallback`, entered with `s ≠ 0` holding the lock, and a node `y` of its spine whose
predecessors `pre` store nothing to `nextTokenId`: the frame's own steps keep it, and so does every
call it makes (`callback_child_quiet`, `RanAt.nextId_kept_of_quiet`). -/
theorem callback_prefix_nextId (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apart : PosmOwnApartIn L) {s : Address} (nonzero : s ≠ 0) {F : Frame.Run.Node}
    (scope : ScopeFrame L F) (recipient : F.start.context.recipient = Posm.addr)
    (entry : entrySelector F = selCallbackEntry) (held : locker (nodeWorldN F) = s)
    {y : Frame.Run.Node} (pre : List Frame.Run.Node)
    (split : pre ++ Frame.Run.spine y.run = Frame.Run.spine F.run)
    (spares : ∀ w ∈ pre, ¬ StoreTo F w Posm.nextTokenIdSlot) :
    sload Posm.addr y.start.state.world Posm.nextTokenIdSlot =
      sload Posm.addr F.start.state.world Posm.nextTokenIdSlot := by
  refine spine_prefix_of_edges (P := fun w => sload Posm.addr w Posm.nextTokenIdSlot =
    sload Posm.addr F.start.state.world Posm.nextTokenIdSlot) pre split rfl ?_
  intro w hw n next before
  have member : w ∈ Frame.Run.spine F.run := by
    rw [← split]
    exact List.mem_append_left _ hw
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
  rcases w with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
  | next stepped rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let c : NextAt F i := ⟨r, _, _, out, stepped, rest, at_⟩
    rcases PosmFrame.next_word (scope.posmFrame recipient) scope.posmCodedStart c
        (k := Posm.nextTokenIdSlot) (by decide) with same | ⟨store, -⟩
    · exact same.trans before
    · exact absurd store (spares _ hw)
  | callDone stepped entered returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let c : DoneAt F i := ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, at_⟩
    exact ((c.kept.2 Posm.addr (.inr (scope.posmCoded member))).sload_eq _).trans before
  | callRan stepped entered child returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let c : RanAt F i := ⟨r, _, _, _, _, _, _, out, stepped, entered, child, returned, rest, at_⟩
    exact (c.nextId_kept_of_quiet runs callsBack apart nonzero scope
      (callback_child_quiet runs nonzero scope recipient entry held c)).trans before

/-- **Across a stretch with no call, `nextTokenId` stays if every plain step keeps it.** For a frame
of the scope and a node `site` reached from its start with no call and no finish between
(`QuietPrefix`). -/
theorem quietPrefix_nextId {G site : Frame.Run.Node} (quiet : Blanc.Lift.QuietPrefix G site)
    (nextKeeps : ∀ {i : Nat} (c : NextAt G i), sload Posm.addr c.state.world Posm.nextTokenIdSlot =
      sload Posm.addr c.r.state.world Posm.nextTokenIdSlot) :
    sload Posm.addr site.start.state.world Posm.nextTokenIdSlot =
      sload Posm.addr G.start.state.world Posm.nextTokenIdSlot := by
  obtain ⟨pre, split, plain⟩ := quiet
  refine spine_prefix_of_edges (P := fun w => sload Posm.addr w Posm.nextTokenIdSlot =
    sload Posm.addr G.start.state.world Posm.nextTokenIdSlot) pre split rfl ?_
  intro w hw n next before
  have member : w ∈ Frame.Run.spine G.run := by
    rw [← split]
    exact List.mem_append_left _ hw
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp member
  have notCall := plain _ hw
  rcases w with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
  | next stepped rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    exact (nextKeeps ⟨r, _, _, out, stepped, rest, at_⟩).trans before
  | callDone stepped entered returned rest =>
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_or, Bool.true_eq_false] at notCall
  | callRan stepped entered child returned rest =>
    simp only [IsCallNode, Frame.Run.Node.head, Frame.Run.Head.spawned?, Option.isSome_some,
      Bool.true_or, Bool.true_eq_false] at notCall

/-- A frame of the scope not running as the position manager keeps `nextTokenId` at a plain step. -/
theorem ScopeFrame.nextId_next_other {G : Frame.Run.Node} (scope : ScopeFrame L G)
    (other : G.start.context.recipient ≠ Posm.addr) {i : Nat} (c : NextAt G i) :
    sload Posm.addr c.state.world Posm.nextTokenIdSlot =
      sload Posm.addr c.r.state.world Posm.nextTokenIdSlot := by
  let node : Frame.Run.Node := ⟨c.r, c.out, .next c.stepped c.rest⟩
  have member : node ∈ Frame.Run.spine G.run := List.mem_of_getElem? c.onSpine
  have ctx : c.r.context = G.start.context := spine_context G.run node member
  exact c.sload_other (scope.posmCoded member) (by rw [ctx]; exact other) _

/-- A frame of the position manager entered with `modifyLiquidities` keeps `nextTokenId` at a plain
step: it stores nothing (`ModifyStoreFree.modify_noSStore`). -/
theorem modify_nextId_next {G : Frame.Run.Node} (scope : ScopeFrame L G)
    (recipient : G.start.context.recipient = Posm.addr) (entry : entrySelector G = selModifyLiquidities)
    {i : Nat} (c : NextAt G i) :
    sload Posm.addr c.state.world Posm.nextTokenIdSlot =
      sload Posm.addr c.r.state.world Posm.nextTokenIdSlot := by
  have frame := scope.posmFrame recipient
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector entry (by decide +kernel)
  rw [show selModifyLiquidities.toU256 =
    Blanc.Lift.UniswapV4.PositionManager.CallSites.modifyLiquiditiesSel by decide +kernel] at word
  have none := Blanc.Lift.UniswapV4.PositionManager.ModifyStoreFree.modify_noSStore frame.code
    frame.entered.pc frame.entered.stack word
  rcases PosmFrame.next_word frame scope.posmCodedStart c (k := Posm.nextTokenIdSlot) (by decide)
    with same | ⟨store, -⟩
  · exact same
  · exact absurd store.2.1 (none _ store.1)

/-- **The manager's `unlock` reaches every call it makes with no call before it.** For a frame of
the scope running as the manager, entered with `unlock`, that finished: every call it makes is the
callback site of `PoolManager.manager_unlock_callback` (the manager calls nothing once the callback
returns, `unlock_resume_no_call`), reached from the frame's start with no call between. -/
theorem unlock_call_quietPrefix {M : Frame.Run.Node} (scope : ScopeFrame L M)
    (mgr : M.start.context.recipient = manager) (entry : entrySelector M = selUnlockSent)
    (finished : Frame.rawFinished M.exit = true) {j : Nat} (c : RanAt M j) :
    Blanc.Lift.QuietPrefix M c.node := by
  have frame : ManagerFrame M := ⟨beq_iff_eq.mpr mgr, scope.facts.executes mgr, scope.facts.entered,
    scope.facts.noStateGas⟩
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector entry (by decide +kernel)
  obtain ⟨-, -, site, sp, resumed, quiet, -, -, -, -, -, -, -, -, next, resume, -⟩ :=
    Blanc.Lift.UniswapV4.PoolManager.manager_unlock_callback frame finished
      scope.facts.frameSized_core (word.trans (by decide +kernel))
  have call : IsCallNode c.node = true := rfl
  obtain ⟨pre, split, plain⟩ := quiet
  have member := c.node_mem
  rw [← split, List.mem_append] at member
  rcases member with early | later
  · have := plain _ early
    rw [call, Bool.true_or] at this
    cases this
  · rw [Blanc.Lift.spine_of_parentNext_some next, List.mem_cons] at later
    rcases later with same | resumedIn
    · rw [same]
      exact ⟨pre, split, plain⟩
    · have := (Blanc.Lift.UniswapV4.PoolManager.unlock_resume_no_call resume _ resumedIn).1
      rw [call] at this
      cases this

/-- **`nextTokenId` at the mint's first store is as where the request started**, given the two code
facts this module does not prove (both owed, see the report of WP5 slot 8):

* `firstCall`: the request frame `R` (`modifyLiquidities`) reaches its `unlock` call `u` with no
  call before it (`QuietPrefix R u.node`);
* `spares`: in the callback frame `F`, no node before `y` stores to `nextTokenId`.

The manager's stretch, from its `unlock` frame's start to the callback call `cb`, has no call
(`unlock_call_quietPrefix`, from the manager's walk).
Then: the request frame stores nothing (`modify_nextId_next`), the manager's steps do not touch the
position manager's storage, a call's child starts with its caller's words, and the callback's stretch
is `callback_prefix_nextId`. The hash premise is `PosmOwnApartIn L`, from the headline's
`PosmSlotsApart` by `PosmOwnApartIn.of_filed`. -/
theorem nextId_at_mint_of (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apart : PosmOwnApartIn L) {R : Frame.Run.Node} (scopeR : ScopeFrame L R)
    (recipientR : R.start.context.recipient = Posm.addr) (entryR : entrySelector R = selModifyLiquidities)
    (nonzero : senderOf R ≠ 0) {i : Nat} (u : RanAt R i) (firstCall : Blanc.Lift.QuietPrefix R u.node)
    (keptU : succeeded u.made.result = true)
    (toManager : u.f.message.context.recipient = manager)
    (selU : calldataSelector u.f.message.context.calldata = selUnlockSent) {j : Nat}
    (cb : RanAt u.childNode j) (keptCb : succeeded cb.made.result = true)
    (toPosm : cb.f.message.context.recipient = Posm.addr)
    (entryF : calldataSelector cb.f.message.context.calldata = selCallbackEntry)
    {y : Frame.Run.Node} (pre : List Frame.Run.Node)
    (split : pre ++ Frame.Run.spine y.run = Frame.Run.spine cb.childNode.run)
    (spares : ∀ w ∈ pre, ¬ StoreTo cb.childNode w Posm.nextTokenIdSlot) :
    sload Posm.addr y.start.state.world Posm.nextTokenIdSlot =
      sload Posm.addr R.start.state.world Posm.nextTokenIdSlot := by
  have frameR := scopeR.posmFrame recipientR
  have scopeM := scopeR.child runs u keptU
  have ctxM : u.cr.context = u.f.message.context := Frame.enter_run_context u.entered
  have mgrM : u.childNode.start.context.recipient = manager := by
    change u.cr.context.recipient = _
    rw [ctxM]
    exact toManager
  have otherM : u.childNode.start.context.recipient ≠ Posm.addr := by
    rw [mgrM]
    exact CarryFrm.manager_ne_posm
  have scopeF := scopeM.child runs cb keptCb
  have ctxF : cb.cr.context = cb.f.message.context := Frame.enter_run_context cb.entered
  have heldU : locker (nodeWorldN u.node) = senderOf R :=
    modify_unlockCalls entryR frameR scopeR.facts.frameSized_core u.node _ u.node_mem u.nodeSpawn
  have heldM : locker (nodeWorldN cb.node) = senderOf R := by
    have kept := (scope_lock posmFrameRules runs u.childNode scopeM).2.2 otherM cb.node cb.node_mem
    exact kept.trans ((u.locker_entered scopeR).trans heldU)
  have heldF : locker (nodeWorldN cb.childNode) = senderOf R := (cb.locker_entered scopeM).trans heldM
  have inF := callback_prefix_nextId runs callsBack apart nonzero scopeF
    (by change cb.cr.context.recipient = _; rw [ctxF]; exact toPosm)
    (by change calldataSelector cb.cr.context.calldata = _; rw [ctxF]; exact entryF) heldF pre split
    spares
  have enterF : sload Posm.addr cb.cr.state.world Posm.nextTokenIdSlot =
      sload Posm.addr cb.r.state.world Posm.nextTokenIdSlot :=
    (callRan_entry_words (n := cb.node) rfl (scopeM.posmCoded cb.node_mem)).1 _
  have managerQuiet := unlock_call_quietPrefix scopeM mgrM
    (by change calldataSelector u.cr.context.calldata = _; rw [ctxM]; exact selU)
    (Frame.finished_of_settlementCommits ((succeeded_bind_settle u.f u.raw).symm.trans keptU)) cb
  have inM := quietPrefix_nextId managerQuiet (scopeM.nextId_next_other otherM)
  have enterM : sload Posm.addr u.cr.state.world Posm.nextTokenIdSlot =
      sload Posm.addr u.r.state.world Posm.nextTokenIdSlot :=
    (callRan_entry_words (n := u.node) rfl (scopeR.posmCoded u.node_mem)).1 _
  have inR := quietPrefix_nextId firstCall (modify_nextId_next scopeR recipientR entryR)
  exact inF.trans (enterF.trans (inM.trans (enterM.trans inR)))

/-- **A `modifyLiquidities` request's every call is its first, to the manager, with `unlock`'s
selector** (`modifyLiquidities_firstCall` for a frame of the scope): for a frame `R` of the position
manager in the scope entered with `modifyLiquidities`, every call `u` that runs code is reached from
`R`'s start with no call or finish before it, and is sent to the manager with `unlock`'s selector. -/
theorem _root_.Blanc.Chain.CallView.RanAt.modifyFirstCall {R : Frame.Run.Node} (scope : ScopeFrame L R)
    (recipient : R.start.context.recipient = Posm.addr) (entry : entrySelector R = selModifyLiquidities)
    {i : Nat} (u : RanAt R i) :
    Blanc.Lift.QuietPrefix R u.node ∧ u.f.message.context.recipient = manager ∧
      calldataSelector u.f.message.context.calldata = selUnlockSent :=
  modifyLiquidities_firstCall (scope.posmFrame recipient) scope.facts.frameSized_core entry
    u.node_mem u.nodeSpawn

/-- **`nextTokenId` at the mint's first store is as where the request started**: `nextId_at_mint_of`
with `firstCall`, `toManager` and `selU` discharged (`RanAt.modifyFirstCall`). For a
`modifyLiquidities` frame `R` of the position manager in the scope, sent by a nonzero sender, a kept
call `u` it makes, a kept call `cb` of `u`'s frame to the position manager with `unlockCallback`'s
selector, and a node `y` of the callback frame before which that frame stores nothing to slot 8
(`spares`, owed by the callback's walk): slot 8 at `y` is slot 8 at `R`'s start. -/
theorem nextId_at_mint (runs : PosmCodeRunsIn L) (callsBack : ManagerCallsBackToUnlocker L)
    (apart : PosmOwnApartIn L) {R : Frame.Run.Node} (scopeR : ScopeFrame L R)
    (recipientR : R.start.context.recipient = Posm.addr) (entryR : entrySelector R = selModifyLiquidities)
    (nonzero : senderOf R ≠ 0) {i : Nat} (u : RanAt R i) (keptU : succeeded u.made.result = true)
    {j : Nat} (cb : RanAt u.childNode j) (keptCb : succeeded cb.made.result = true)
    (toPosm : cb.f.message.context.recipient = Posm.addr)
    (entryF : calldataSelector cb.f.message.context.calldata = selCallbackEntry)
    {y : Frame.Run.Node} (pre : List Frame.Run.Node)
    (split : pre ++ Frame.Run.spine y.run = Frame.Run.spine cb.childNode.run)
    (spares : ∀ w ∈ pre, ¬ StoreTo cb.childNode w Posm.nextTokenIdSlot) :
    sload Posm.addr y.start.state.world Posm.nextTokenIdSlot =
      sload Posm.addr R.start.state.world Posm.nextTokenIdSlot :=
  have first := u.modifyFirstCall scopeR recipientR entryR
  nextId_at_mint_of runs callsBack apart scopeR recipientR entryR nonzero u first.1 keptU first.2.1
    first.2.2 cb keptCb toPosm entryF pre split spares

end

end Blanc.V4.Proof
