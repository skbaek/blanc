import Blanc.Uniswap.V4.Withdrawal

/-!
# EDITED COPY of the position token's owner and who may act on it, under Uniswap's names

For the Uniswap v4 restatement (user, 2026-12-05: "Yes, rename it"). The withdrawal draft called
the owner of a position token its "holder", and the accounts that may act on the token "on the
holder's side", a phrase of the draft's own. Uniswap's position manager is an ERC-721 contract: a
token has an **owner** (`ownerOf`), and the check it runs before any change to a position is
`_isApprovedOrOwner` (through its `onlyIfApproved` modifier, which reverts with `NotApproved`).
"Holder" also clashes with the solvency headlines' `holders`, the holders of the manager's
ERC-6909 claim tokens. These copies take Uniswap's names:

* `Blanc.V4.Lp.holder` becomes `Lp.owner`;
* `Blanc.V4.Lp.OnHolderSide` becomes `Lp.ApprovedOrOwner`;
* `Blanc.V4.Posm.listedPre` is restated over `Lp.owner`, under the same name.

Only the names and the comments differ: each copy equals its original by `rfl` (below).

**To adopt**: rename the originals in `Blanc/Uniswap/V4/Withdrawal.lean` and drop this file.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4

/-- **The owner of position token `t`** (`ownerOf(t)`, the ERC-721 owner); zero when the token does
not exist. -/
def Lp.owner (w : World) (t : U256) : Address :=
  wordAddr (sload Posm.addr w (hashSlot (Posm.tokenPre t Posm.ownerOfBase) 0))

/-- **`a` may act on position token `t`**, by the position manager's own check
(`_isApprovedOrOwner`): the token exists (it has an owner), `a` is not the zero address, and `a` is
the token's owner, the address approved for the token (`getApproved(t)`), or an operator the owner
approved for all its tokens (`isApprovedForAll(owner, a)`). (`a` is asked not to be zero because a
token with no approval has the zero address as its approved address.) -/
def Lp.ApprovedOrOwner (w : World) (a : Address) (t : U256) : Prop :=
  Lp.owner w t ≠ 0 ∧ a ≠ 0 ∧
    (a = Lp.owner w t ∨ a = Lp.approved w t ∨ Lp.IsOperator w (Lp.owner w t) a)

/-- The position manager's words a withdrawal reads, by their preimages: the token's owner,
approval, subscriber and record, the owner's operator entries for `a`, and the pool's key. -/
def Posm.listedPre (w : World) (t : U256) (a : Address) : List Bytes :=
  [Posm.tokenPre t Posm.ownerOfBase, Posm.tokenPre t Posm.approvedBase, Posm.tokenPre t Posm.subscriberBase,
    Posm.tokenPre t Posm.infoBase, Posm.operatorInnerPre (Lp.owner w t), Posm.operatorPre (Lp.owner w t) a,
    Posm.poolKeyPre w t]

theorem owner_eq (w : World) (t : U256) : Lp.owner w t = Blanc.V4.Lp.holder w t := rfl

theorem approvedOrOwner_eq (w : World) (a : Address) (t : U256) :
    Lp.ApprovedOrOwner w a t = Blanc.V4.Lp.OnHolderSide w a t := rfl

theorem listedPre_eq (w : World) (t : U256) (a : Address) :
    Posm.listedPre w t a = Blanc.V4.Posm.listedPre w t a := rfl

end Blanc.V4.Headline
