import Blanc.Uniswap.V4.Proof.Interface

/-!
# The book, the ghost and the history invariant at the root (H9), and fresh words (H2)

Goal `blanc-uniswap-line-v1`, unit hist-b. The history induction behind `v4_solvent` carries an
invariant `HistInvToken` (and `HistInvEther`) over the kept places from the rooted place `p`: a
ghost (one C2 model pool per pool key) related to the world, and the backing inequality for the
**book**, the manager's obligations and posted deltas read from storage masked to the preimages
the manager hashed since `p` (design `proof/interface.md`, sections 0, 3 and 6).

**Definitions.** The book, the ghost and the hash side (`PreApart`, `FreshZero`, `Attributed`,
`wordAt`, `keyOfPre`, `poolKeysOf`, `claimHoldersOf`, `deltaAccountsOf`, `deltaPresOf`,
`nonzeroDeltas`, `posOf`, `viewOn`, `poolStoreOn`, `Ghost`, `RelOn`, `book`) were provisional here
and now live in the interface (`Blanc/Uniswap/V4/Proof/Interface.lean`), as the walk side's review
restated them: `deltaAccountsOf` by the exact `deltaPre` filter, `RelOn`'s uninitialised branch with
no gross liquidity, and `FreshZero` excluding the four constants' strings. `HistInvToken`,
`HistInvEther` and `UnattributedKept` are the history side's and stay here. `UnattributedKept` is
what the induction will carry from the segment hypothesis's `frame` clause and Jaune locality (J1),
stated so that H2 can take it as a premise rather than build on a walk clause.

* `HistInvRootTokenStatement`, `HistInvRootEtherStatement` (H9): the invariant holds at the root.
* `FreshZeroAtStatement` (H2): a preimage the manager hashes after a place, and that is not one of
  the four transient constants' strings, has zero persistent and transient words at that place.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4

noncomputable section

open Classical

/-- **Unattributed words are kept from the root** (this unit's; what the induction carries): every
manager word below `2^256` whose slot is not attributed to what the manager hashed from `p` to `a`
or to the four transient constants holds at `a` what it held at `p`. -/
def UnattributedKept (hist : History) (p a : hist.Place) : Prop :=
  ∀ n < 2 ^ 256, ¬ Attributed (spanPre manager hist p a ++ constantPres) n →
    sload manager (hist.world a) n = sload manager (hist.world p) n ∧
      tload manager (hist.world a) n = tload manager (hist.world p) n

/-! ## The history invariant (provisional) -/

/-- **The history invariant for a token** at a place `q` (the ledger started at `p`). -/
def HistInvToken (hist : History) (c : Token) (p q : hist.Place) : Prop :=
  ∃ G : Ghost, RelOn (spanPre manager hist p q) (hist.world q) G ∧
    let bal : World → Nat := fun w => c.balance w manager
    let lhs : ℚ := book (spanPre manager hist p q) (hist.world q) G c.addr +
      (unposted hist c.addr bal p q c.addr : ℚ) + (inProgress hist c.addr bal p q : ℚ)
    lhs ≤ (bal (hist.world q) : ℚ) ∧
      (syncedCurrency (hist.world q) = c.addr → lhs ≤ (syncedReserve (hist.world q) : ℚ))

/-- **The history invariant for ether** at a place `q`. -/
def HistInvEther (hist : History) (p q : hist.Place) : Prop :=
  ∃ G : Ghost, RelOn (spanPre manager hist p q) (hist.world q) G ∧
    book (spanPre manager hist p q) (hist.world q) G 0 +
        (unposted hist 0 etherBalance p q 0 : ℚ) + (etherInFlight hist q : ℚ)
      ≤ (etherBalance (hist.world q) : ℚ)

/-! ## Statements -/

/-- **H9 for a token**: at a rooted place the history invariant holds (from `p` to `p`). -/
def HistInvRootTokenStatement : Prop :=
  ∀ (hist : History) (c : Token) (p : hist.Place), ManagerRooted hist p → HistInvToken hist c p p

/-- **H9 for ether**: at a rooted place the history invariant holds (from `p` to `p`). -/
def HistInvRootEtherStatement : Prop :=
  ∀ (hist : History) (p : hist.Place), ManagerRooted hist p → HistInvEther hist p p

/-- **Owed: no manager site is open in the scan at the root.** The scan's open and just-closed call
sites at a rooted place are not sited in a frame running as the manager. Quiet says no manager
frame is open at `p`; tying the scan's stack to the open frames over the whole history (every
open site's frame is open, every closed site's frame is the point's) is a scan invariant this unit
did not prove. H9 is proved from it (`histInv_root_token`, `histInv_root_ether`). -/
def ScanQuietRootStatement : Prop :=
  ∀ (hist : History) (tok : Address) (bal : World → Nat) (p : hist.Place), ManagerRooted hist p →
    ∀ e ∈ (scan hist tok bal p p).stack ++ (scan hist tok bal p p).closed, RunsAs manager e.siteCtx = false

/-- **H2, fresh words at a place.** From a rooted `p`, under the hash premise from `p` to `b` over
any listed preimages, at a place `a` (with `p ≤ a ≤ b`) at which the unattributed words are kept
from the root: every preimage hashed from `p` to `b` or listed, that is neither hashed from `p` to
`a` nor one of the four transient constants' strings, has zero persistent and transient words at
every record offset at `a`. -/
def FreshZeroAtStatement : Prop :=
  ∀ (hist : History) (p a b : hist.Place) (L : Finset Bytes),
    ManagerRooted hist p → p ≤ a → a ≤ b → HashesApart hist p b L → UnattributedKept hist p a →
    ∀ x ∈ spanPre manager hist p b ++ L.toList, x ∉ spanPre manager hist p a → x ∉ constantPres →
      ∀ j ∈ slotOffsets, sload manager (hist.world a) (hashSlot x j) = 0 ∧
        tload manager (hist.world a) (hashSlot x j) = 0

/-- **H2, the design's form**: `FreshZero` over what the manager hashed up to `a`, for any new
preimages among those hashed up to `b` or listed, none of them a constant's string. -/
def FreshZeroDesignStatement : Prop :=
  ∀ (hist : History) (p a b : hist.Place) (L : Finset Bytes) (new : List Bytes),
    ManagerRooted hist p → p ≤ a → a ≤ b → HashesApart hist p b L → UnattributedKept hist p a →
    (∀ x ∈ new, x ∈ spanPre manager hist p b ++ L.toList ∧ x ∉ constantPres) →
      FreshZero (spanPre manager hist p a) new (hist.world a)

end

end Blanc.V4.Proof
