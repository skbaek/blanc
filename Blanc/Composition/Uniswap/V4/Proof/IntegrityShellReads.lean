import Blanc.Lift.UniswapV4.PositionManager.ShellReads
import Blanc.Composition.Uniswap.V4.Proof.IntegrityShell

/-!
# `LockerIsAtHandlerReads`, reduced to its two ordering facts

Goal `blanc-uniswap-line-v1`, row B2e's lemma for B2f (`IntegrityShellStatement.lean`). Of the
three request entries:

* `modifyLiquidities` never reaches a handler's lock read (`modify_noHandlerRead`: the actions run
  in the manager's callback, not in this frame), so `LockerIs` is not needed there;
* in `unlockCallback` the lock is as the frame found it at every node (`callback_locker_constant`,
  B2e), so what remains is that the frame's sender is the manager wherever a handler reads the lock
  (`CallbackReadsFromManager`: the `onlyPoolManager` check at `0x18b5` comes first);
* in `modifyLiquiditiesWithoutUnlock` what remains is that the lock holds the sender wherever a
  handler reads it (`WithoutUnlockReadsHeld`: the `TSTORE` of `CALLER` at `0x157a` comes first,
  and the frame writes the lock nowhere else before `0x15a2`, which is followed by `STOP`).

`lockerIsAtHandlerReads_of` assembles the statement from the two remaining facts. Both are
ordering facts along the frame's spine (a node at a given program counter is preceded by another);
neither is a hypothesis of the headline: they are what is left to prove.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.ShellSites
open Blanc.Lift.UniswapV4.PositionManager.ShellReads

/-- The Lift module's list is the statement's. -/
theorem handlerReadPcs_eq : handlerReadPcs = handlerLockReads := rfl

/-- **A `modifyLiquidities` frame never executes a handler's lock read**, at any node of its own
spine, in any run. -/
theorem modify_noHandlerRead {F : Frame.Run.Node} (entry : entrySelector F = selModifyLiquidities)
    (frame : PosmFrame F) :
    ∀ g ∈ Frame.Run.spine F.run, g.start.pc ∉ handlerLockReads := by
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector entry
    (by decide +kernel)
  rw [show selModifyLiquidities.toU256 = Arm.modify.selector by decide +kernel] at word
  exact modify_awayFromReads frame.code frame.entered.pc frame.entered.stack word

/-- **What remains for `modifyLiquiditiesWithoutUnlock`**: wherever a handler reads the lock, the
lock holds the frame's sender. -/
def WithoutUnlockReadsHeld : Prop :=
  ∀ F : Frame.Run.Node, entrySelector F = selModifyLiquiditiesWithoutUnlock → PosmFrame F →
    AllStaticProtectedKept F → FrameSized F → LockKept F →
      ∀ g ∈ Frame.Run.spine F.run, g.start.pc ∈ handlerLockReads →
        locker (nodeWorldN g) = senderOf F

/-- **What remains for `unlockCallback`**: if a handler reads the lock anywhere on the frame's spine,
the frame's sender is the manager. -/
def CallbackReadsFromManager : Prop :=
  ∀ F : Frame.Run.Node, entrySelector F = selCallbackEntry → PosmFrame F →
    AllStaticProtectedKept F → FrameSized F →
      ∀ g ∈ Frame.Run.spine F.run, g.start.pc ∈ handlerLockReads → senderOf F = manager

/-- **`LockerIsAtHandlerReads` from the two ordering facts.** -/
theorem lockerIsAtHandlerReads_of (held : WithoutUnlockReadsHeld)
    (fromManager : CallbackReadsFromManager) : LockerIsAtHandlerReads := by
  intro F row frame prot sized kept g hg read
  simp only [rowB2ef, List.mem_cons, List.not_mem_nil, or_false] at row
  rcases row with entry | entry | entry
  · exact absurd read (modify_noHandlerRead entry frame g hg)
  · exact Or.inl ⟨entry, held F entry frame prot sized kept g hg read⟩
  · exact Or.inr ⟨entry, fromManager F entry frame prot sized g hg read,
      callback_locker_constant entry frame kept g hg⟩

end Blanc.V4.Proof
