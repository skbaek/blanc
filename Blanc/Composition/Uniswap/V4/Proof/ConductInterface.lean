import Blanc.Composition.Uniswap.V4.Proof.IntegrityInterface

/-!
# What the one conduct premise needs of the position manager's code walks (stated, not proved)

Goal `blanc-uniswap-line-v1`, section 8 ("The chain connects"). `Headline/Conduct.lean` states that
the one conduct premise (`OwnersSideSendsNothing`) gives integrity's `KeptBy`
(`v4_conduct_gives_kept`, `v4_conduct_gives_kept_throughout`) and the summed fee statement's
`Undisturbed` (`v4_conduct_gives_undisturbed`). This module states the two facts of the deployed
position manager those proofs need and that no walk deliverable of `Proof/IntegrityInterface.lean`
gives. Nothing here is proved and nothing is an axiom.

## Why the frame rules do not suffice

`KeptBy` asks of a call by an account that may act on position `t` that it leave `t` the same.
Integrity's frame rules (`PosmFrameStores`, `PosmFrameShape.liquidityCalls`) license each store to
one of `t`'s words, and each `modifyLiquidity` with salt `t`, by a check for `t` that the frame's
sender or the lock's holder passes. For a stranger the check fails, and that is integrity's
argument. For the owner's side the check passes, so the rules allow such a store whatever the call
data names: in the rules, the token checked is the token stored, but nothing ties it to the call's
data (`TransferStore`, `Lift/UniswapV4/PositionManager/TransferKit.lean`, keeps the token
existential). The same holds inside the owner's side's request, where the manager calls the
position manager back (`unlockCallback`, sender the manager) while the owner's side holds the
lock: the handlers' check passes there too.

So the connectors need the identity of the token with the call's data, which is what the two
statements below say.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- **A store to one of the token words of `t`**: its owner, approval, subscriber or record word. -/
def StoresTokenWord (F w : Frame.Run.Node) (t : U256) : Prop :=
  StoreTo F w (tokenSlot t Posm.ownerOfBase) ∨ StoreTo F w (tokenSlot t Posm.approvedBase) ∨
    StoreTo F w (tokenSlot t Posm.subscriberBase) ∨ StoreTo F w (tokenSlot t Posm.infoBase)

/-- **W1, the ERC-721 entries name the token they store** (rows B2a, B2c, B2d). In a frame of the
position manager entered with `approve`, a transfer, `subscribe` or `unsubscribe`, under the
antecedents of the frame rules and the hash premise for `t`:

1. a store to a token word of `t` is made only if the call data names `t` (`NamesPosition`: the
   token's word of `approve`, the transfers and the subscription entries);
2. in a frame entered with `setApprovalForAll`, a store to the operator word of `t`'s owner for
   `a` makes `a` no operator, or the call data sets an operator (`SetsOperator`).

The walks of those rows prove the stores' keys by value identity with a token they keep
existential; this asks them to carry the token from the call data word it is loaded from. -/
def PosmTokenEntriesName : Prop :=
  ∀ F : Frame.Run.Node, PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    ∀ (ref : World) (t : U256) (a : Address), PosmPreApart (ownHashes F ++ watchedPre ref t a) →
      (entrySelector F ∈ rowB2a ++ rowB2c ++ rowB2d → ∀ w, StoresTokenWord F w t →
          NamesPosition t F.start.context.calldata) ∧
        (entrySelector F = selSetApprovalForAll → ∀ w, StoreTo F w (operatorSlot (Lp.owner ref t) a) →
          bits (storedWord w) 0 8 = 0 ∨ SetsOperator F.start.context.calldata)

/-- **W2, a request none of whose actions is about `t` leaves `t` alone** (rows B2e, B2f, B2g's
remainder). In a frame of the position manager entered with the plain encoding of a list of
actions none of which is about `t` (`PosmAction.About`): as `modifyLiquidities` or
`modifyLiquiditiesWithoutUnlock` (`actionsRequest`), or as the manager calls back
`unlockCallback` with it (`callbackRequest`), under the antecedents of the frame rules and the hash
premise for `t`:

1. a store to a token word of `t` comes after a check that `t` has no owner (a minting); and
2. a call to the manager's `modifyLiquidity` whose salt is `t` comes after the same check.

It is `PosmRequestSpares` widened from requests with no burn and no minting to requests that may
burn or mint other tokens, with the liquidity call added. The handlers' walks (increase, decrease,
burn, increase from deltas) are asked to carry the token from the first word of the action's
parameters, and the action loop to give each action's parameters, not only its code
(`callback_codes`). -/
def PosmRequestsName : Prop :=
  ∀ F : Frame.Run.Node, PosmFrame F → AllStaticProtectedKept F → FrameSized F →
    ∀ (entry : Entry) (acts : List PosmAction) (t : U256),
      (F.start.context.calldata = actionsRequest entry acts ∨
        F.start.context.calldata = callbackRequest acts) →
      F.start.context.calldata.length < 2 ^ 32 → (∀ act ∈ acts, ¬ act.About t) →
      ∀ (ref : World) (a : Address), PosmPreApart (ownHashes F ++ watchedPre ref t a) →
        (∀ w, StoresTokenWord F w t → CheckedBefore F w (Unminted t)) ∧
          ∀ (c : Frame.Run.Node) (s : Spawn), c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
            s.child.message.context.recipient = manager →
            calldataSelector s.child.message.context.calldata = selModifyLiquidity →
            calldataWord s.child.message.context.calldata 8 = t.toNat →
            CheckedBefore F c (Unminted t)

end Blanc.V4.Proof
