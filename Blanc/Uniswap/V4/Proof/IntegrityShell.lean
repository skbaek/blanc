import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PositionManager.ShellSites
import Blanc.Uniswap.V4.Proof.IntegrityStoreFree
import Blanc.Uniswap.V4.Proof.IntegrityShellStatement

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
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.ShellSites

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

end Blanc.V4.Proof
