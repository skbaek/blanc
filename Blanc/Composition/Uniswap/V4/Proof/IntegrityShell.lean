import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PositionManager.ShellSites
import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellLock
import Blanc.Composition.Uniswap.V4.Proof.IntegrityStoreFree
import Blanc.Composition.Uniswap.V4.Proof.IntegrityShellStatement

/-!
# Row B2e, the request shell: what the lock writes give

Goal `blanc-uniswap-line-v1`, D14, row B2e. `ShellSites.arm_tstoreSites` says where each request
entry can write the lock word. This module turns it into the interface's terms:

* `locker_constant_of_noTStore` (contract-neutral in form): a frame of the position manager none
  of whose own steps is a `TSTORE` keeps the lock's holder at every node, if its calls return the
  lock as they found it (`LockKept`).
* `callback_noTStore`, `callback_locker_constant`, `callback_lockRestored`: an `unlockCallback`
  frame writes no transient word, so (with `LockKept`) the holder is the one at entry at every
  node, in particular at every finishing node (`lockRestored`), whatever the run's exit.
* `withoutUnlock_lockRestored`, `modify_lockRestored`: the walk of either shell from the frame's
  first instruction (`ShellLock.shellWalk`): the lock was clear at entry (`isNotLocked`) and is
  zero where the frame finishes, so the holder is zero at both.
* `modify_unlockCalls`: `modifyLiquidities` calls out only while its sender holds the lock;
  `withoutUnlock_unlockCalls`, `callback_unlockCalls`: these two entries send no `unlock`
  (`HandlersSendNoUnlock`, row B2f's fact).
* `posmShellRules_rowB2ef`: row B2e's part of the frame rules, with B2f's fact as hypothesis.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.ShellSites
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0)
open Blanc.Lift.UniswapV4.PositionManager.ShellLock (Shell Clears lockOf four_le_length shellWalk)

/-- **No lock write, no change of holder**: if no step of the frame's own spine is a `TSTORE` and
its calls return the lock as they found it, the holder at every node is the holder at entry. -/
theorem locker_constant_of_noTStore {F : Frame.Run.Node}
    (noTransient : ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .tstore)))
    (kept : LockKept F) :
    ∀ m ∈ Frame.Run.spine F.run, locker (nodeWorldN m) = locker (nodeWorldN F) := by
  intro m hm
  apply spine_all_of_edges (P := fun w => locker w = locker (nodeWorldN F)) rfl _ m hm
  intro w hw n next previous
  by_cases spawned : IsCallNode w = true
  · exact (kept w hw spawned n next).trans previous
  · have unchanged := quiet_parentNext_transient (Bool.eq_false_iff.mpr spawned) next (noTransient w hw)
    apply Eq.trans _ previous
    unfold locker tload
    rw [unchanged]

/-- The dispatcher's selector word of a frame whose entry selector is `n`. -/
private theorem selectorWord {F : Frame.Run.Node} {n : Nat} (h : entrySelector F = n)
    (small : n < 2 ^ 32) :
    Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>> (Bytes.toU256 [0xe0]).toNat =
      n.toU256 :=
  Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector h small

private theorem callbackSelector : selCallbackEntry = 0x91dd7346 := by decide +kernel

/-- **An `unlockCallback` frame writes no transient word**, at any node, in any run. -/
theorem callback_noTStore {F : Frame.Run.Node} (entry : entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) :
    ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .tstore)) := by
  rw [callbackSelector] at entry
  have word := selectorWord entry (by decide)
  rw [show (0x91dd7346 : Nat).toU256 = Arm.callback.selector by decide +kernel] at word
  intro w hw op
  have site := arm_tstoreSites .callback frame.code frame.entered.pc frame.entered.stack word w hw op
  simp only [Arm.tstoreSites, List.not_mem_nil] at site

/-- **In an `unlockCallback` frame the holder of the lock is the one at entry**, at every node,
if the frame's calls return the lock as they found it. -/
theorem callback_locker_constant {F : Frame.Run.Node} (entry : entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) (kept : LockKept F) :
    ∀ m ∈ Frame.Run.spine F.run, locker (nodeWorldN m) = locker (nodeWorldN F) :=
  locker_constant_of_noTStore (callback_noTStore entry frame) kept

/-- **`lockRestored` for `unlockCallback`.** -/
theorem callback_lockRestored {F : Frame.Run.Node} (entry : entrySelector F = selCallbackEntry)
    (frame : PosmFrame F) :
    LockKept F → ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true →
      locker (nodeWorldN m) = locker (nodeWorldN F) :=
  fun kept m hm _ => callback_locker_constant entry frame kept m hm

/-! ### The two shells' walk -/

/-- The lock's slot is the key the bytecode pushes. -/
private theorem lockSlot_key :
    Posm.lockSlot.toU256 = Blanc.Lift.UniswapV4.PositionManager.ShellLock.lockKey := by
  decide +kernel

/-- The holder of the lock, from the position manager's lock word. -/
private theorem locker_lockOf (w : World) : locker w = wordAddr (lockOf w Posm.addr).toNat := by
  unfold locker tload lockOf
  rw [lockSlot_key]

/-- A shell's ABI selector. -/
private def shellAbi : Shell → Nat
  | .withoutUnlock => selModifyLiquiditiesWithoutUnlock
  | .modify => selModifyLiquidities

/-- A shell's selector as four bytes. -/
private def shellBytes : Shell → Bytes
  | .withoutUnlock => [0x4a, 0xfe, 0x39, 0x3c]
  | .modify => [0xdd, 0x46, 0x50, 0x8f]

/-- **The walk of either shell, from the frame's first instruction**: at every finishing node the
lock word is zero and its address part was zero at entry; every call of `modifyLiquidities` is
made while the lock word holds the frame's sender. -/
private theorem shellFrame (e : Shell) {F : Frame.Run.Node} (entry : entrySelector F = shellAbi e)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ x ∈ Frame.Run.spine F.run,
      (IsFinishNode x = true → Clears (nodeWorldN F) F.start.context.recipient x) ∧
        ∀ s, nodeSpawn x = some s → e.calls F.start.context x s := by
  have small : shellAbi e < 2 ^ 32 := by cases e <;> decide +kernel
  have word := selectorWord entry small
  rw [show (shellAbi e).toU256 = e.selector by cases e <;> decide +kernel] at word
  have bytes : shellAbi e = (Bytes.toU256 (shellBytes e)).toNat := by cases e <;> decide +kernel
  have long := four_le_length (S := shellBytes e) (by cases e <;> rfl) (by cases e <;> decide)
    (entry.trans bytes)
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  exact shellWalk e word long sized.1 spine rfl frame.entered.stack memory rfl

/-- `lockRestored` for a shell: the holder is zero where the frame finishes and was zero at entry. -/
private theorem shell_lockRestored (e : Shell) {F : Frame.Run.Node} (entry : entrySelector F = shellAbi e)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true →
      locker (nodeWorldN m) = locker (nodeWorldN F) := by
  intro m hm fin
  obtain ⟨atEnd, atEntry⟩ := (shellFrame e entry frame sized m hm).1 fin
  rw [beq_iff_eq.mp frame.runsAs] at atEnd atEntry
  have finishZero : wordAddr (lockOf m.start.state.world Posm.addr).toNat = 0 := by
    rw [atEnd]
    rfl
  have entryZero : wordAddr (lockOf (nodeWorldN F) Posm.addr).toNat = 0 := by
    unfold wordAddr bits
    rw [Nat.pow_zero, Nat.div_one, atEntry]
    rfl
  rw [locker_lockOf, locker_lockOf]
  exact finishZero.trans entryZero.symm

/-- **A shell that finishes was entered with the lock clear**: if either shell's frame reaches a
finishing node, the holder of the lock was zero where the frame was entered (`isNotLocked`). So a
shell entered while a request holds the lock (the holder not zero) does not finish. -/
private theorem shell_entryClear (e : Shell) {F : Frame.Run.Node} (entry : entrySelector F = shellAbi e)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true → locker (nodeWorldN F) = 0 := by
  intro m hm fin
  obtain ⟨_, atEntry⟩ := (shellFrame e entry frame sized m hm).1 fin
  rw [beq_iff_eq.mp frame.runsAs] at atEntry
  rw [locker_lockOf]
  unfold wordAddr bits
  rw [Nat.pow_zero, Nat.div_one, atEntry]
  rfl

/-- **A finishing `modifyLiquiditiesWithoutUnlock` frame was entered with the lock clear.** -/
theorem withoutUnlock_entryClear {F : Frame.Run.Node}
    (entry : entrySelector F = selModifyLiquiditiesWithoutUnlock) (frame : PosmFrame F)
    (sized : FrameSized F) :
    ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true → locker (nodeWorldN F) = 0 :=
  shell_entryClear .withoutUnlock entry frame sized

/-- **A finishing `modifyLiquidities` frame was entered with the lock clear.** -/
theorem modify_entryClear {F : Frame.Run.Node} (entry : entrySelector F = selModifyLiquidities)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true → locker (nodeWorldN F) = 0 :=
  shell_entryClear .modify entry frame sized

/-- **`lockRestored` for `modifyLiquiditiesWithoutUnlock`**, whatever the run's exit. -/
theorem withoutUnlock_lockRestored {F : Frame.Run.Node}
    (entry : entrySelector F = selModifyLiquiditiesWithoutUnlock) (frame : PosmFrame F)
    (sized : FrameSized F) :
    ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true →
      locker (nodeWorldN m) = locker (nodeWorldN F) :=
  shell_lockRestored .withoutUnlock entry frame sized

/-- **`lockRestored` for `modifyLiquidities`**, whatever the run's exit. -/
theorem modify_lockRestored {F : Frame.Run.Node} (entry : entrySelector F = selModifyLiquidities)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ m ∈ Frame.Run.spine F.run, IsFinishNode m = true →
      locker (nodeWorldN m) = locker (nodeWorldN F) :=
  shell_lockRestored .modify entry frame sized

/-- **`unlockCalls` for `modifyLiquidities`**: the frame calls out only while its sender holds the
lock. -/
theorem modify_unlockCalls {F : Frame.Run.Node} (entry : entrySelector F = selModifyLiquidities)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
      locker (nodeWorldN c) = senderOf F := by
  intro c s hc spawn
  have holds := (shellFrame .modify entry frame sized c hc).2 s spawn
  change lockOf c.start.state.world F.start.context.recipient = F.start.context.caller.toU256 at holds
  rw [beq_iff_eq.mp frame.runsAs] at holds
  rw [locker_lockOf]
  unfold nodeWorldN senderOf
  rw [holds, wordAddr_toNat]

/-- `unlockCalls` for an entry that sends no `unlock`. -/
private theorem unlockCalls_of_none {F : Frame.Run.Node}
    (none : ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run →
      nodeSpawn c = some s → s.child.message.context.recipient = manager →
      calldataSelector s.child.message.context.calldata ≠ selUnlockSent) :
    ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run →
      nodeSpawn c = some s → s.child.message.context.recipient = manager →
      calldataSelector s.child.message.context.calldata = selUnlockSent →
      locker (nodeWorldN c) = senderOf F :=
  fun c s hc spawn toManager unlock => (none c s hc spawn toManager unlock).elim

/-- **Row B2e's part of the frame rules** for the request entries, with row B2f's fact that no
handler sends `unlock`. -/
theorem posmShellRules_rowB2ef (b2f : HandlersSendNoUnlock) : PosmShellRulesOn (· ∈ rowB2ef) := by
  intro F selected frame static sized
  simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false] at selected
  rcases selected with entry | entry | entry
  · exact ⟨fun c s hc spawn _ _ => modify_unlockCalls entry frame sized c s hc spawn,
      fun _ => modify_lockRestored entry frame sized⟩
  · exact ⟨unlockCalls_of_none (b2f F (.inl entry) frame static sized),
      fun _ => withoutUnlock_lockRestored entry frame sized⟩
  · exact ⟨unlockCalls_of_none (b2f F (.inr entry) frame static sized),
      callback_lockRestored entry frame⟩

end Blanc.V4.Proof
