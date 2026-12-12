import Blanc.Composition.Lift.UniswapV4.PositionManager.ShellReadsWalk
import Blanc.Composition.Uniswap.V4.Proof.IntegrityShellReads

/-!
# `LockerIsAtHandlerReads`, proved

Goal `blanc-uniswap-line-v1`, row B2f. The two ordering facts that `lockerIsAtHandlerReads_of`
(`IntegrityShellReads.lean`) leaves are proved here by walking each frame from its first
instruction (`ShellReadsWalk`):

* `withoutUnlockReadsHeld`: in `modifyLiquiditiesWithoutUnlock`, the `TSTORE` of `CALLER` comes
  before the action loop, whose closure writes no transient word, and whose calls keep the holder
  (`LockKept`);
* `callbackReadsFromManager`: in `unlockCallback`, the `onlyPoolManager` check comes before any
  handler read, and its failing side reverts.

`lockerIsAtHandlerReads` is the statement, with no hypothesis.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager
open Blanc.Lift.UniswapV4.PositionManager.ShellReadsWalk

/-- The holder of the lock is the walk's holder of the position manager's lock word. -/
private theorem locker_eq_holder (x : Frame.Run.Node) :
    locker (nodeWorldN x) = holder Posm.addr x := by
  unfold locker tload holder ShellLock.lockOf nodeWorldN
  rw [show Posm.lockSlot.toU256 = ShellLock.lockKey by decide +kernel]

/-- **`modifyLiquiditiesWithoutUnlock` reads the lock only while it holds the sender.** -/
theorem withoutUnlockReadsHeld : WithoutUnlockReadsHeld := by
  intro F entry frame _ sized kept g hg read
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector entry
    (by decide +kernel)
  rw [show selModifyLiquiditiesWithoutUnlock.toU256 = ShellLock.Shell.selector .withoutUnlock by
    decide +kernel] at word
  have long := ShellLock.four_le_length (S := [0x4a, 0xfe, 0x39, 0x3c]) rfl (by decide)
    (entry.trans (by decide +kernel))
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have recipient : F.start.context.recipient = Posm.addr := beq_iff_eq.mp frame.runsAs
  have keeps : SpineAll (KeepsHolder F.start.context.recipient) F := by
    intro c hc call n next
    rw [recipient, ← locker_eq_holder, ← locker_eq_holder]
    exact kept c hc call n next
  have held := withoutUnlock_held word long sized.1 spine rfl frame.code frame.entered.stack keeps
    g hg (handlerReadPcs_eq ▸ read)
  rw [recipient] at held
  rw [locker_eq_holder]
  exact held

/-- **`unlockCallback` reads the lock only when the manager called it.** -/
theorem callbackReadsFromManager : CallbackReadsFromManager := by
  intro F entry frame _ sized g hg read
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector entry
    (by decide +kernel)
  rw [show selCallbackEntry.toU256 = Bytes.toU256 [0x91, 0xdd, 0x73, 0x46] by decide +kernel] at word
  have long := ShellLock.four_le_length (S := [0x91, 0xdd, 0x73, 0x46]) rfl (by decide)
    (entry.trans (by decide +kernel))
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  exact callback_fromManager word long sized.1 spine rfl frame.code frame.entered.stack g hg
    (handlerReadPcs_eq ▸ read)

/-- **Row B2f: `LockerIsAtHandlerReads`.** -/
theorem lockerIsAtHandlerReads : LockerIsAtHandlerReads :=
  lockerIsAtHandlerReads_of withoutUnlockReadsHeld callbackReadsFromManager

end Blanc.V4.Proof
