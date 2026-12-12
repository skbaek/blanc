import Blanc.Composition.Uniswap.V4.Proof.IntegrityInterface
import Blanc.Composition.Uniswap.V4.Headline.Withdrawal

/-!
# How H-req reaches inside the owner's request: the walk facts (C2, Option A, F1, F2)

Goal `blanc-uniswap-line-v1`. `PosmRequestSpares` (H-req) speaks of a frame whose input is literally
the request's. Inside the owner's own withdrawal the carry must know that every frame of the position
manager that can store the token's words under the owner's lock has such an input. These are the code
facts that make it so (decided 2026-12-11 after three countercases of the span carry):

* `PosmUnlockEntry` (F1, entry part): only a frame entered with `modifyLiquidities` sends the manager
  `unlock`. Owed by the WSL walks (the analogue of `DelegateSite.delegatecall_entrySelector`).
* `PosmUnlockForwards` (H-unlock, B2e): such a frame sends `unlock` the actions it was given.
* `PosmMulticallDelegates` (H-multi, B2h): `multicall` passes on only the calls it was given.
* `PosmCallsSelfOutsideRows` (F2, H-self, B1): the position manager calls itself, other than by
  `multicall`'s delegation, only with selectors no row of the frame rules licenses.

The manager's side (H-fwd: the callback gets the `unlock` data, and the manager calls the position
manager only back) is stated beside its proof. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- The data `modifyLiquidities` sends the manager's `unlock` for a request whose actions are
`acts`: the selector, then the actions as an ABI `bytes`. -/
def unlockRequest (acts : List PosmAction) : Bytes :=
  (wordOf selUnlockSent).drop 28 ++ wordOf 32 ++ Lp.abiBytes (encodeActions acts)

/-- **F1: only `modifyLiquidities` sends `unlock`.** A frame of the position manager (under the
frame rules' antecedents) that sends the manager a call with `unlock`'s selector was entered with
`modifyLiquidities`. `[no preimage]` -/
def PosmUnlockEntry : Prop :=
  ∀ F : Frame.Run.Node, PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
      s.child.message.context.recipient = manager →
      calldataSelector s.child.message.context.calldata = selUnlockSent →
      entrySelector F = selModifyLiquidities

/-- **H-unlock: `modifyLiquidities` sends `unlock` the actions it was given.** -/
def PosmUnlockForwards : Prop :=
  ∀ F : Frame.Run.Node, PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    ∀ (deadline : Nat) (acts : List PosmAction),
      F.start.context.calldata = actionsRequest (.unlocking deadline) acts →
      ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
        s.child.message.context.recipient = manager →
        calldataSelector s.child.message.context.calldata = selUnlockSent →
        s.child.message.context.calldata = unlockRequest acts

/-- **H-multi: `multicall` passes on only the calls it was given.** -/
def PosmMulticallDelegates : Prop :=
  ∀ F : Frame.Run.Node, PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    ∀ first second : Bytes, F.start.context.calldata = bundle first second →
      ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
        s.child.message.context.calldata = first ∨ s.child.message.context.calldata = second

/-- **F2 (H-self): the position manager calls itself only outside the rows**, but by `multicall`'s
own delegation: a call a frame of the position manager sends to the position manager's address has
a selector that no row of the frame rules licenses, unless the frame is a `multicall`. -/
def PosmCallsSelfOutsideRows : Prop :=
  ∀ F : Frame.Run.Node, PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    entrySelector F ≠ selMulticall →
    ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
      s.child.message.context.recipient = Posm.addr →
      calldataSelector s.child.message.context.calldata ∉
        rowB2a ++ rowB2b ++ rowB2c ++ rowB2d ++ rowB2ef ++ rowB2h

end Blanc.V4.Proof
