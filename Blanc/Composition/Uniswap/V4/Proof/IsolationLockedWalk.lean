import Blanc.Lift.UniswapV4.PoolManager.LockFlag
import Blanc.Lift.UniswapV4.PoolManager.ModifyLiquidityEntry
import Blanc.Chain.SpineInvariant
import Blanc.Composition.Uniswap.V4.Proof.IsolationUnlockedWalk

/-!
# A frame that makes a kept `modifyLiquidity` call was entered unlocked (WP5, transfer guard, R1/R2)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation), item (c), the transfer guard's entry step.
The unlocked walk (`IsolationUnlockedWalk`) needs the manager unlocked where a request's action frame
starts. This holds for both entries at once (R1 for the callback, R2 for
`modifyLiquiditiesWithoutUnlock`), by the locked-preservation induction:

* `lockedWalk`: a finished frame of the scope entered with the manager locked finishes locked, and,
  if it does not run as the manager, is locked at every node. A step of a frame not running as the
  manager keeps the manager's transient storage (`head_keeps`); a kept call enters its child locked
  and returns its child's exit word (`RanAt.returned_kept`, by the induction); a call that did not
  commit or finished at entry keeps it. A manager frame entered locked finishes locked when its calls
  that start locked resume locked (`managerFrame_finishLocked`: `unlock` locks again before it
  finishes), which the induction gives for its calls.
* `entered_unlocked_of_modifyCall`: a finished frame of the scope not running as the manager that
  makes a kept `modifyLiquidity` call to the manager was entered unlocked: were it entered locked,
  the manager's `modifyLiquidity` frame would be entered locked, and a finished one was entered
  unlocked (`manager_modifyLiquidity_parameters`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

theorem locked_of_accountKept {w w' : World} (h : AccountKept manager w w') (hl : Locked w) :
    Locked w' := by
  unfold Locked at hl ⊢
  rw [h.tload_eq]
  exact hl

section
variable {L : List Item}

/-- A kept call of a frame of the scope, whose child finishes locked when entered locked, resumes
locked when made locked; a call that did not commit resumes locked too. -/
theorem _root_.Blanc.Chain.CallView.RanAt.locked_resumes {F : Frame.Run.Node} (scope : ScopeFrame L F) {i : Nat} (c : RanAt F i)
    (child : succeeded c.made.result = true → Locked c.cr.state.world →
      ∀ e, c.raw = .ok e → Locked e.state.world)
    (inv : Locked c.r.state.world) : Locked c.state.world := by
  by_cases kept : succeeded c.made.result = true
  · have words := (callRan_entry_words (n := c.node) rfl (scope.managerCoded c.node_mem)).2.1 unlockedSlot
    have entered : Locked c.cr.state.world := by
      unfold Locked at inv ⊢
      rw [words]
      exact inv
    obtain ⟨e, rawEq, keptA⟩ := c.returned_kept (scope.managerCoded c.node_mem) kept
    exact locked_of_accountKept keptA (child kept entered e rawEq)
  · exact locked_of_transient_eq (c.rollback_words (Bool.eq_false_iff.mpr kept)).1 inv

/-- The edges of a frame of the scope at a call node (a message operation), given its kept calls'
children finish locked when entered locked. -/
theorem locked_messageEdge {F : Frame.Run.Node} (scope : ScopeFrame L F)
    (child : ∀ {i : Nat} (c : RanAt F i), succeeded c.made.result = true → Locked c.cr.state.world →
      ∀ e, c.raw = .ok e → Locked e.state.world) :
    ∀ w ∈ Frame.Run.spine F.run,
      (∃ x, w.start.context.code.getOp w.start.pc = some (.next (.message x))) →
      Locked (nodeWorldN w) → ∀ n, w.parentNext = some n → Locked (nodeWorldN n) := by
  intro w member msg inv n next
  obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
  rcases w with ⟨r, out, run⟩
  cases run with
  | halt | callDoneEnd | callRanEnd =>
    simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
  | next stepped rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    obtain ⟨mop, opEq⟩ := msg
    exact locked_of_transient_eq
      (parentNext_message_next_transient (n := ⟨r, out, .next stepped rest⟩) (n' := ⟨_, out, rest⟩)
        opEq rfl rfl) inv
  | callDone stepped entered returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let d : DoneAt F k := ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, at_⟩
    exact locked_of_transient_eq d.kept.1 inv
  | callRan stepped entered child' returned rest =>
    simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
    subst next
    let d : RanAt F k := ⟨r, _, _, _, _, _, _, out, stepped, entered, child', returned, rest, at_⟩
    exact d.locked_resumes scope (child d) inv

/-- **The locked walk**: a finished frame of the scope entered with the manager locked finishes
locked, and, if it does not run as the manager, is locked at every node of its spine. -/
theorem lockedWalk (runs : PosmCodeRunsIn L) :
    ∀ F : Frame.Run.Node, ScopeFrame L F → Frame.rawFinished F.exit = true →
      Locked F.start.state.world →
      (∀ e, F.exit = .ok e → Locked e.state.world) ∧
        (F.start.context.recipient ≠ manager → ∀ n ∈ Frame.Run.spine F.run, Locked (nodeWorldN n)) := by
  intro F
  induction F using Frame.Run.Node.strongRec with
  | step F ih =>
  intro scope fin start
  have child : ∀ {i : Nat} (c : RanAt F i), succeeded c.made.result = true →
      Locked c.cr.state.world → ∀ e, c.raw = .ok e → Locked e.state.world := fun c kept entered =>
    (ih c.childNode c.lt (scope.child runs c kept)
      (Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept))
      entered).1
  -- the exit, from the frame's last node
  have exit : (∀ n ∈ Frame.Run.spine F.run, IsFinishNode n = true → Locked (nodeWorldN n)) →
      ∀ e, F.exit = .ok e → Locked e.state.world := by
    intro finish e exited
    rcases F with ⟨r0, out0, run0⟩
    obtain ⟨i, r', stepped, at_⟩ := halt_of_finished run0 fin
    have member := List.mem_of_getElem? at_
    change out0 = .ok e at exited
    subst exited
    rcases e with ⟨o, s⟩ | ⟨o, s⟩ | ⟨o, s⟩
    · have head : (Frame.Run.Node.mk r' (.ok (.finished o s)) (.halt stepped)).head =
          .halt (.ok (.finished o s)) := rfl
      have safe : r'.context.recipient = manager → r'.getOp ≠ some (.halt .selfdestruct) := fun mgr =>
        (code_spine_safe (a := manager) (code := managerCode) scope.facts.entered.pc
          scope.facts.executes _ member mgr).1
      exact locked_of_accountKept
        (finished_node_keeps_account (protected_of_code (scope.managerCoded member)) safe head)
        (finish _ member rfl)
    · cases fin
    · cases fin
  by_cases mgr : F.start.context.recipient = manager
  · have frame := scope.managerFrame mgr
    refine ⟨exit (Blanc.Lift.UniswapV4.PoolManager.managerFrame_finishLocked frame fin start
      (locked_messageEdge scope child)), fun h => absurd mgr h⟩
  · have nodes : ∀ n ∈ Frame.Run.spine F.run, Locked (nodeWorldN n) := by
      refine spine_all_of_edges start ?_
      intro w member n next inv
      have ctx : w.start.context = F.start.context := spine_context F.run w member
      obtain ⟨k, at_⟩ := List.mem_iff_getElem?.mp member
      rcases w with ⟨r, out, run⟩
      cases run with
      | halt | callDoneEnd | callRanEnd =>
        simp only [Frame.Run.Node.parentNext, reduceCtorEq] at next
      | next stepped rest =>
        simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
        subst next
        have kept := head_keeps manager ⟨r, out, .next stepped rest⟩
          (by change r.context.recipient ≠ manager; rw [ctx]; exact mgr)
          (protected_of_code (scope.managerCoded member))
        unfold HeadKeeps at kept
        simp only [Frame.Run.Node.head] at kept
        exact locked_of_accountKept kept inv
      | callDone stepped entered returned rest =>
        simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
        subst next
        let d : DoneAt F k := ⟨r, _, _, _, _, _, out, stepped, entered, returned, rest, at_⟩
        exact locked_of_transient_eq d.kept.1 inv
      | callRan stepped entered child' returned rest =>
        simp only [Frame.Run.Node.parentNext, Option.some.injEq] at next
        subst next
        let d : RanAt F k := ⟨r, _, _, _, _, _, _, out, stepped, entered, child', returned, rest, at_⟩
        exact d.locked_resumes scope (child d) inv
    exact ⟨exit fun n member _ => nodes n member, fun _ => nodes⟩

/-- **A frame that makes a kept `modifyLiquidity` call to the manager was entered unlocked** (R1 and
R2): for a finished frame of the scope not running as the manager, and a kept call of it to the
manager selecting `modifyLiquidity`. -/
theorem entered_unlocked_of_modifyCall (runs : PosmCodeRunsIn L) {A : Frame.Run.Node}
    (scope : ScopeFrame L A) (fin : Frame.rawFinished A.exit = true)
    (notManager : A.start.context.recipient ≠ manager) {i : Nat} (c : RanAt A i)
    (toManager : c.childNode.start.context.recipient = manager)
    (sel : calldataSelector c.made.message.context.calldata = selModifyLiquidity)
    (kept : succeeded c.made.result = true) : Unlocked A.start.state.world := by
  by_contra unlocked
  have start : Locked A.start.state.world := by
    unfold Unlocked at unlocked
    unfold Locked
    exact Classical.not_not.mp unlocked
  have atC : Locked (nodeWorldN c.node) :=
    ((lockedWalk runs A scope fin start).2 notManager) c.node c.node_mem
  have words := (callRan_entry_words (n := c.node) rfl (scope.managerCoded c.node_mem)).2.1 unlockedSlot
  have entered : Locked c.childNode.start.state.world := by
    change Locked c.cr.state.world
    unfold Locked at atC ⊢
    rw [words]
    exact atC
  have scopeC := scope.child runs c kept
  have frameC := scopeC.managerFrame toManager
  have finC : Frame.rawFinished c.childNode.exit = true :=
    Frame.finished_of_settlementCommits ((succeeded_bind_settle c.f c.raw).symm.trans kept)
  have entry : Blanc.Lift.UniswapV4.PoolManager.managerSelectorWord c.childNode.start.context =
      Nat.toU256 0x5a6bcfda := by
    have ctxChild : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
    refine managerSelectorWord_of_selector (by decide) ?_
    change calldataSelector c.cr.context.calldata = _
    rw [ctxChild]
    exact sel.trans selModifyLiquidity_eq
  have open_ := (Blanc.Lift.UniswapV4.PoolManager.manager_modifyLiquidity_parameters frameC finC
    scopeC.facts.frameSized_core entry).1
  unfold Unlocked at open_
  unfold Locked at entered
  exact open_ entered

end

end Blanc.V4.Proof
