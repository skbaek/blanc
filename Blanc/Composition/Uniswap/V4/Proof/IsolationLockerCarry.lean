import Blanc.Chain.SpineCarry
import Blanc.Composition.Uniswap.V4.Proof.IsolationQuietRows
import Blanc.Composition.Uniswap.V4.Proof.IntegrityBlockCarryFrame
import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellReadsWalk

/-!
# Below a request, the lock holder is the request's sender (WP5 part b)

Goal `blanc-uniswap-line-v1`, WP5 (request isolation). Once a request shell
(`modifyLiquidities` or `modifyLiquiditiesWithoutUnlock`) has taken the lock for its sender `s`,
every call that runs code below it, at any depth, kept or not, starts
with `s` holding the lock; and no kept one runs a request shell, since a shell that finishes was
entered with the lock clear (`modify_entryClear`, `withoutUnlock_entryClear`) and `s ≠ 0`.

* `withoutUnlock_heldCalls`: `modifyLiquiditiesWithoutUnlock` calls out only while its sender
  holds the lock, if its calls return the lock as they found it (`LockKept`, which every frame of
  the scope has: `scope_lock`); the twin of `modify_unlockCalls`.
* `locker_held_of_scope`: a frame of the scope that runs no shell keeps the holder it was
  entered with at every node of its spine (the position manager's other entries write no
  transient word, `posm_noTStore_of_not_shell`; other code cannot write it, `scope_lock`).
* `RanAt.not_shell`: a kept call entered while a nonzero holder holds the lock runs no shell.
* `heldCarry`: the `SpineCarry` instance; `shell_lockHeld` (either shell; `request_lockHeld`,
  `withoutUnlock_lockHeld` its cases) and `held_below` its uses.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **A call that runs a request shell of the position manager.** -/
def ShellCall (ctx : CallContext) : Prop :=
  ctx.recipient = Posm.addr ∧ calldataSelector ctx.calldata ∈ shellSelectors

open Blanc.Lift Blanc.Lift.UniswapV4.PositionManager Blanc.Lift.UniswapV4.PositionManager.ShellReadsWalk in
/-- **`modifyLiquiditiesWithoutUnlock` calls out only while its sender holds the lock**, if the
frame's calls return the lock as they found it: the walk from the frame's first instruction
(`ShellReadsWalk.withoutUnlock_spawnHeld`) stores `CALLER` into the lock word before the action
loop, whose closure writes no transient word. -/
theorem withoutUnlock_heldCalls {F : Frame.Run.Node}
    (entry : entrySelector F = selModifyLiquiditiesWithoutUnlock) (frame : PosmFrame F)
    (sized : FrameSized F) (kept : LockKept F) :
    ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
      locker (nodeWorldN c) = senderOf F := by
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector entry
    (by decide +kernel)
  rw [show selModifyLiquiditiesWithoutUnlock.toU256 = ShellLock.Shell.selector .withoutUnlock by
    decide +kernel] at word
  have long := ShellLock.four_le_length (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide)
    (entry.trans (by decide +kernel))
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have toHolder (x : Frame.Run.Node) :
      locker (nodeWorldN x) = holder F.start.context.recipient x := by
    rw [recipient]
    unfold locker tload holder ShellLock.lockOf nodeWorldN
    rw [show Posm.lockSlot.toU256 = ShellLock.lockKey by decide +kernel]
  have keeps : SpineAll (KeepsHolder F.start.context.recipient) F := by
    intro c hc call n next
    rw [← toHolder, ← toHolder]
    exact kept c hc call n next
  intro c s hc spawn
  rw [toHolder]
  exact withoutUnlock_spawnHeld word long sized.1 spine rfl frame.code frame.entered.stack keeps
    c hc s spawn

section
variable {L : List Item}

/-- **A frame of the scope that runs no shell keeps its entry holder** at every node of its spine. -/
theorem locker_held_of_scope (runs : PosmCodeRunsIn L) {F : Frame.Run.Node} (scope : ScopeFrame L F)
    (notShell : ¬ ShellCall F.start.context) :
    ∀ n ∈ Frame.Run.spine F.run, locker (nodeWorldN n) = locker (nodeWorldN F) := by
  have lock := scope_lock posmFrameRules runs F scope
  by_cases recipient : F.start.context.recipient = Posm.addr
  · have frame := scope.posmFrame recipient
    exact locker_constant_of_noTStore
      (posm_noTStore_of_not_shell frame fun selected => notShell ⟨recipient, selected⟩)
      (lockKept_of_callsRestoreBy scope.posmCodedStart lock.2.1)
  · intro n member
    exact lock.2.2 recipient n member

/-- The frame a call runs is entered with its caller's lock holder. -/
theorem _root_.Blanc.Chain.CallView.RanAt.locker_entered {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) (scope : ScopeFrame L F) :
    locker c.cr.state.world = locker (nodeWorldN c.node) := by
  unfold locker nodeWorldN
  rw [(spawn_entry_words c.stepped c.entered (scope.posmCoded c.node_mem)).2.1]
  rfl

/-- A halt whose exit finished is a finishing node. -/
private theorem isFinishNode_halt {r : Frame.Running} {out : Except Fault Frame.Exit}
    (stepped : step r = out.map Step.exit) (finished : Frame.rawFinished out = true) :
    IsFinishNode ⟨r, out, .halt stepped⟩ = true := by
  cases out with
  | error => cases finished
  | ok e =>
    cases e with
    | finished => rfl
    | _ => cases finished

/-- A finished child ends at a finishing node of its spine. -/
private theorem finish_node_of_commits {F : Frame.Run.Node} {i : Nat} (c : RanAt F i)
    (kept : succeeded c.made.result = true) :
    ∃ m ∈ Frame.Run.spine c.childNode.run, IsFinishNode m = true := by
  have commits : Frame.settlementCommits c.f c.raw = true := by
    rw [← succeeded_bind_settle]
    exact kept
  have finished := Frame.finished_of_settlementCommits commits
  obtain ⟨j, r', stepped, at_⟩ := halt_of_finished c.child finished
  exact ⟨_, List.mem_of_getElem? at_, isFinishNode_halt stepped finished⟩

/-- **A kept call entered while a nonzero holder holds the lock runs no request shell.** -/
theorem _root_.Blanc.Chain.CallView.RanAt.not_shell (runs : PosmCodeRunsIn L) {F : Frame.Run.Node} {i : Nat} (c : RanAt F i)
    (scope : ScopeFrame L F) (kept : succeeded c.made.result = true)
    (held : locker c.cr.state.world ≠ 0) : ¬ ShellCall c.f.message.context := by
  rintro ⟨recipient, selected⟩
  have ctx : c.cr.context = c.f.message.context := enter_run_context c.entered
  have child := scope.child runs c kept
  have frame := child.posmFrame (by change c.cr.context.recipient = _; rw [ctx]; exact recipient)
  have sized := child.facts.frameSized_core
  have selC : entrySelector c.childNode ∈ shellSelectors := by
    change calldataSelector c.cr.context.calldata ∈ _
    rw [ctx]
    exact selected
  obtain ⟨m, member, fin⟩ := finish_node_of_commits c kept
  have zero : locker (nodeWorldN c.childNode) = 0 := by
    simp only [shellSelectors, List.mem_cons, List.not_mem_nil, or_false] at selC
    rcases selC with entry | entry
    · exact modify_entryClear entry frame sized m member fin
    · exact withoutUnlock_entryClear entry frame sized m member fin
  have same : nodeWorldN c.childNode = c.cr.state.world := rfl
  rw [same] at zero
  exact held zero

/-- **The frames the carry walks**, for a lock holder `s`: in the scope, and either a request
shell's frame of the position manager sent by `s` (which takes the lock for `s` before it calls),
or a frame running no shell, entered with `s` holding the lock. -/
structure HeldFrm (L : List Item) (s : Address) (F : Frame.Run.Node) : Prop where
  scope : ScopeFrame L F
  shape : (F.start.context.recipient = Posm.addr ∧ entrySelector F ∈ shellSelectors ∧
      senderOf F = s) ∨ (¬ ShellCall F.start.context ∧ locker (nodeWorldN F) = s)

/-- **What the carry sees of a call**: if code ran, it started with `s` holding the lock, and, if
kept, it ran no request shell. -/
def HeldSeen (s : Address) : Item → Prop
  | .step _ => True
  | .call made _ _ => made.ranCode = true →
      locker made.start = s ∧ (succeeded made.result = true → ¬ ShellCall made.message.context)

/-- Every call of a walked frame is made with `s` holding the lock. -/
theorem HeldFrm.locker_call (runs : PosmCodeRunsIn L) {s : Address} {F : Frame.Run.Node} {i : Nat}
    (frm : HeldFrm L s F) (c : RanAt F i) : locker (nodeWorldN c.node) = s := by
  rcases frm.shape with ⟨recipient, entry, sender⟩ | ⟨notShell, entered⟩
  · have frame := frm.scope.posmFrame recipient
    simp only [shellSelectors, List.mem_cons, List.not_mem_nil, or_false] at entry
    rcases entry with entry | entry
    · exact (modify_unlockCalls entry frame frm.scope.facts.frameSized_core c.node _ c.node_mem
        c.nodeSpawn).trans sender
    · have kept := lockKept_of_callsRestoreBy frm.scope.posmCodedStart
        (scope_lock posmFrameRules runs F frm.scope).2.1
      exact (withoutUnlock_heldCalls entry frame frm.scope.facts.frameSized_core kept c.node _
        c.node_mem c.nodeSpawn).trans sender
  · exact (locker_held_of_scope runs frm.scope notShell c.node c.node_mem).trans entered

/-- **The carry**: walked frames stay walked across kept calls, and every call they make is seen. -/
theorem heldCarry (runs : PosmCodeRunsIn L) {s : Address} (nonzero : s ≠ 0) :
    SpineCarry (HeldFrm L s) (fun _ => False) (fun _ => True) (HeldSeen s) where
  instruction _ _ _ := trivial
  next _ _ _ := trivial
  halt _ _ _ _ _ _ := trivial
  callDone _ _ _ := ⟨trivial, fun ran => by cases ran⟩
  enter _ _ _ := trivial
  rollback _ _ _ _ := trivial
  jumped _ _ jumped := jumped.elim
  descend c frm _ _ kept _ := by
    have entered := (c.locker_entered frm.scope).trans (frm.locker_call runs c)
    refine ⟨frm.scope.child runs c kept, .inr ⟨?_, entered⟩⟩
    have ctx : c.cr.context = c.f.message.context := enter_run_context c.entered
    change ¬ ShellCall c.cr.context
    rw [ctx]
    exact c.not_shell runs frm.scope kept (entered ▸ nonzero)
  returned _ _ _ _ _ _ := trivial
  callSeen c frm _ _ _ := by
    have entered := (c.locker_entered frm.scope).trans (frm.locker_call runs c)
    intro _
    exact ⟨entered, fun kept => c.not_shell runs frm.scope kept (entered ▸ nonzero)⟩

/-- **Below a request shell, the holder is its sender.** In a frame of the position manager in the
scope entered with either request shell (`modifyLiquidities`, `modifyLiquiditiesWithoutUnlock`),
sent by a nonzero sender, every call that runs code at any depth of what the frame did starts with
the sender holding the lock, and no kept one runs a request shell. -/
theorem shell_lockHeld (runs : PosmCodeRunsIn L) {R : Frame.Run.Node} (scope : ScopeFrame L R)
    (recipient : R.start.context.recipient = Posm.addr) (entry : entrySelector R ∈ shellSelectors)
    (nonzero : senderOf R ≠ 0) :
    ∀ x ∈ everywhere (did R.run), HeldSeen (senderOf R) x :=
  ((heldCarry runs nonzero).frame R ⟨scope, .inl ⟨recipient, entry, rfl⟩⟩ trivial).2.2

/-- **Below a request, the holder is its sender.** In a `modifyLiquidities` frame of the position
manager in the scope, sent by a nonzero sender, every call that runs code at any depth of what the
frame did starts with the sender holding the lock, and no kept one runs a request shell. -/
theorem request_lockHeld (runs : PosmCodeRunsIn L) {R : Frame.Run.Node} (scope : ScopeFrame L R)
    (recipient : R.start.context.recipient = Posm.addr) (entry : entrySelector R = selModifyLiquidities)
    (nonzero : senderOf R ≠ 0) :
    ∀ x ∈ everywhere (did R.run), HeldSeen (senderOf R) x :=
  shell_lockHeld runs scope recipient (by rw [entry]; exact List.mem_cons_self) nonzero

/-- **Below a `modifyLiquiditiesWithoutUnlock` request, the holder is its sender**, as
`request_lockHeld`. -/
theorem withoutUnlock_lockHeld (runs : PosmCodeRunsIn L) {R : Frame.Run.Node}
    (scope : ScopeFrame L R) (recipient : R.start.context.recipient = Posm.addr)
    (entry : entrySelector R = selModifyLiquiditiesWithoutUnlock) (nonzero : senderOf R ≠ 0) :
    ∀ x ∈ everywhere (did R.run), HeldSeen (senderOf R) x :=
  shell_lockHeld runs scope recipient
    (by rw [entry]; exact List.mem_cons_of_mem _ List.mem_cons_self) nonzero

/-- **Below a frame running no shell, entered with a nonzero holder, the holder stays.** -/
theorem held_below (runs : PosmCodeRunsIn L) {F : Frame.Run.Node} (scope : ScopeFrame L F)
    (notShell : ¬ ShellCall F.start.context) (nonzero : locker (nodeWorldN F) ≠ 0) :
    ∀ x ∈ everywhere (did F.run), HeldSeen (locker (nodeWorldN F)) x :=
  ((heldCarry runs nonzero).frame F ⟨scope, .inr ⟨notShell, rfl⟩⟩ trivial).2.2

end

end Blanc.V4.Proof
