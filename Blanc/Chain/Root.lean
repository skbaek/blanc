import Blanc.Chain.History
import Blanc.Chain.Account

/-!
# A contract rooted at a place: fresh and quiet

The starting condition of a statement about one contract over a history: at the place, the
contract's account is as its creation leaves it (`Fresh`: the given code, a persistent storage of
the given shape at every one of the `2^256` slots, an empty transient storage), and nothing is using
it there and nothing there will be undone (`Quiet`). Both take the contract's address, its code and
its storage shape as parameters; the contract's own statements pin them (for the Uniswap v4
PoolManager: `Blanc.V4.manager`, `Blanc.V4.managerCode`, `Blanc.V4.OwnerOnly`).

Moved from the Uniswap v4 statements, where they named the PoolManager (goal `blanc-uniswap-line-v1`,
episode `mac-uni-param-20261128`). Why each clause is there is in that goal's review
(`statements/v4/REVIEW.md`): the slots are read below `2^256` only (finding B: a slot read as a
natural number aliases one below `2^256`), and the three point clauses exclude a root inside a frame
that is later undone, a root inside a frame of the contract between two of its writes, and a root
while the contract is scheduled for deletion (finding A).
-/

namespace Blanc.Chain

open Jaune

/-- **Account `a` as its creation leaves it**, in a world: its code is `code`; at every slot
`k < 2^256` its persistent word `x` satisfies `store k x`; and every transient word `k < 2^256` is
zero. -/
def Fresh (a : Address) (code : ByteArray) (store : Nat → Nat → Prop) (w : World) : Prop :=
  w.state.getCode a = code ∧ (∀ k < 2 ^ 256, store k (sload a w k)) ∧ ∀ k < 2 ^ 256, tload a w k = 0

/-- **Nothing is using account `a` at a point, and nothing at it will be undone**: the point is
never undone (`Point.kept`: its frames and its root commit), no frame whose storage account is `a`
is open at it, and `a` is not scheduled for deletion at it. -/
def Quiet (a : Address) (pt : Point) : Prop :=
  pt.kept = true ∧ (∀ ctx ∈ pt.openFrames, ctx.recipient ≠ a) ∧ a ∉ pt.deleting

/-- **Rooted at a place**: "the contract at `a` has just been deployed and nothing has used it
yet": at `p` its account is fresh with code `code` and storage shape `store`, and the point is
quiet for `a`. -/
def Rooted (a : Address) (code : ByteArray) (store : Nat → Nat → Prop) (hist : History) (p : hist.Place) :
    Prop :=
  Fresh a code store (hist.world p) ∧ Quiet a (hist.pt p)

end Blanc.Chain
