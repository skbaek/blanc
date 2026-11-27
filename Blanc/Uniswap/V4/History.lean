import Blanc.Uniswap.V4.Layout
import Blanc.Chain.History

/-!
# The manager's rooting at a place of a history

The history view itself (`Blanc.Chain.History`, its points and places) is contract-neutral and lives
in `Blanc/Chain/History.lean`. What stays here is about the PoolManager: its account as its creation
leaves it (`FreshManager`), a point at which nothing is using it and nothing at it will be undone
(`Quiet`), and the place at which both hold (`Rooted`).
-/

namespace Blanc.V4

open Jaune Blanc.Chain

/-- **The manager's account as its creation leaves it**, in a world: the deployed runtime, a
persistent storage whose only nonzero word is the owner's, at slot 0 (every one of the `2^256`
slots read), and an empty transient storage. -/
def FreshManager (w : World) : Prop :=
  w.state.getCode manager = managerCode ∧
    (∃ owner : Nat, ∀ k < 2 ^ 256, sload w k = if k = ownerSlot then owner else 0) ∧
    ∀ k < 2 ^ 256, tload w k = 0

/-- **Nothing is using the manager at a point, and nothing at it will be undone**: the point is
never undone (`Point.kept`: its frames and its root commit), no frame whose storage account is the
manager is open at it, and the manager is not scheduled for deletion at it. -/
def Quiet (pt : Point) : Prop :=
  pt.kept = true ∧ (∀ ctx ∈ pt.openFrames, ctx.recipient ≠ manager) ∧ manager ∉ pt.deleting

/-- **Rooted at a place**: "the manager has just been deployed and nothing has used it yet".
The user's decision of 2026-11-28 (item F: rooted at the manager's creation, with a separate
creation lemma) with the master's repair after the review (finding A): at `p` the manager's
account is as its creation leaves it (`FreshManager`), and the point is quiet (`Quiet`).
The creation lemma (not this unit) shows that the return boundary of the manager's creation frame
on mainnet is such a place. -/
def Rooted (tr : History) (p : tr.Place) : Prop :=
  FreshManager (tr.world p) ∧ Quiet (tr.pt p)

/-- A frame runs as the manager: its storage account is the manager. -/
def InManager (ctx : CallContext) : Bool := ctx.recipient == manager

end Blanc.V4
