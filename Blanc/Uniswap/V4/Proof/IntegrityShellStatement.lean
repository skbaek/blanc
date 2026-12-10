import Blanc.Uniswap.V4.Proof.IntegrityInterface

/-!
# Row B2e's lemma for B2f: who holds the lock where a handler reads it

Goal `blanc-uniswap-line-v1`, D14, row B2e (the request shell). The action handlers check
`onlyIfApproved(msgSender(), tokenId)`, and `msgSender()` is `Locker.get()`: a `TLOAD` of the lock
word. The deployed position manager (`Posm.code`) has twelve `TLOAD` instructions, all of the lock
word: the two `isNotLocked` checks (`0x154e` in `modifyLiquiditiesWithoutUnlock`, `0x211e` in
`modifyLiquidities`), the `msgSender()` view (`0x2071`), and the nine reads inside the action
handlers listed in `handlerLockReads`.

`LockerIsAtHandlerReads` is the second part of `LockerPasses` (`LockerIs`), at every node of a
request frame's own spine where the frame executes one of those nine reads: B2f cites it at the
node of its check (the read of `msgSender()` that feeds the `onlyIfApproved` comparison), with the
frame's antecedents and `LockKept`. In a `modifyLiquidities` frame no handler runs, so it holds
vacuously there; in `modifyLiquiditiesWithoutUnlock` the lock holds the frame's sender
(`isNotLocked` set it); in `unlockCallback` the frame's sender is the manager (`onlyPoolManager`)
and the lock is as the frame found it (no handler writes it).

This module states it only; the proof is B2e's (`IntegrityShell.lean`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- **The handlers' reads of the lock**: the program counters of the nine `TLOAD` instructions of
the deployed position manager that read `msgSender()` inside an action handler. Every other
`TLOAD` of the code is an `isNotLocked` check (`0x154e`, `0x211e`) or the `msgSender()` view
(`0x2071`). -/
def handlerLockReads : List Nat :=
  [0x3cf8, 0x3dfb, 0x3e80, 0x3f9a, 0x4171, 0x41e7, 0x4a38, 0x4aa2, 0x4b8d]

/-- **`LockerIs` where a handler reads the lock** (row B2e's lemma for B2f). In a frame of the
position manager entered by one of the request entries (`rowB2ef`), under the antecedents of the
frame rules, if the frame's calls return the lock as they found it (`LockKept`), then at every node
of the frame's own spine that executes one of the handlers' reads of the lock, the holder of the
lock is who `LockerIs` says, in the world at that node. -/
def LockerIsAtHandlerReads : Prop :=
  ∀ F : Frame.Run.Node, entrySelector F ∈ rowB2ef → PosmFrame F → AllStaticProtectedKept F →
    FrameSized F → LockKept F →
      ∀ g ∈ Frame.Run.spine F.run, g.start.pc ∈ handlerLockReads → LockerIs F (nodeWorldN g)

end Blanc.V4.Proof
