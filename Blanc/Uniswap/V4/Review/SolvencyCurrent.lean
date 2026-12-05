import Blanc.Uniswap.V4.Solvency

/-!
# Uniswap v4 solvency: the statements as they are frozen today

A review copy, for side-by-side reading with `SolvencyProposed.lean`. Nothing here is new and
nothing here is proved: the two statements below are the text of `Blanc.V4.v4_solvent` and
`Blanc.V4.v4_solvent_ether` in `Blanc/Uniswap/V4/Solvency.lean` at Blanc `9e21dc644` (Jaune
`eadc6fcf1`), copied by hand. Each copy is checked against the real definition by `rfl`, so this
file stops elaborating if the two ever differ.

Their proofs (`v4_solvent_holds`, `v4_solvent_ether_holds`) are in
`Blanc/Uniswap/V4/Proof/V4Headlines.lean`, which this file does not import.

Section 2 lists every project term a reader has to open to read the statements, in the order the
statements use them. Put the cursor on a `#check` or `#print` line to see the term.
-/

namespace Blanc.V4.Review

open Jaune Blanc.Chain Blanc.V4

/-! ## 1. The two statements -/

/-- The frozen `v4_solvent`, copied. -/
def current_v4_solvent : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (c : Token) (p q : hist.Place),
    ManagerRooted hist p → p ≤ q → hist.Observed q → Locked (hist.world q) →
    Token.HonestOn manager c hist p q →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      HashesApart hist p q (listedPre c.addr holders positions) →
      obligations (hist.world q) c.addr holders positions ≤ c.balance (hist.world q) manager

/-- The frozen `v4_solvent_ether`, copied. -/
def current_v4_solvent_ether : Prop :=
  ∀ (hist : History), UnderManagerForks hist → ∀ (p q : hist.Place), ManagerRooted hist p → p ≤ q →
    hist.Observed q → Locked (hist.world q) → hist.EtherBelowFrom p →
    ∀ (holders : Finset Address) (positions : Finset Pos),
      HashesApart hist p q (listedPre 0 holders positions) →
      obligations (hist.world q) 0 holders positions ≤ etherBalance (hist.world q)

/-- The copy is the frozen statement. -/
example : current_v4_solvent = v4_solvent := rfl

/-- The copy is the frozen statement. -/
example : current_v4_solvent_ether = v4_solvent_ether := rfl

/-! ## 2. What a reader has to open

In the order the statements use them. "Jaune" marks what Jaune's adequacy file
(`Jaune/Check/ExecutionAdequacy.lean`) ties to the executable; everything else is Blanc's. -/

/-! ### The chain -/

-- Jaune. A list of blocks the block function accepted, from `start` to `now`.
#check @Jaune.History
-- Every block is under a fork from Cancun through BPO2.
#print Blanc.V4.UnderManagerForks

/-! ### Places: the project's own vocabulary for "a moment of the history" -/

-- One moment: a world plus twelve labels (tip, restored, closes, visit, frame, path, rootCommits,
-- kept, openFrames, deleting, ...).
#print Blanc.Chain.Point
-- The list of all moments, in order: block tips, each transaction's preparation and settlement
-- sub-steps, and one point per executed instruction and per return from a call.
#print Jaune.History.points
-- A place is a position in that list.
#print Jaune.History.Place
#print Jaune.History.pt
#print Jaune.History.world
-- The places the conclusion speaks at: a block tip, or the entry of a frame that is never undone.
#print Jaune.History.Observed

/-! ### The starting place `p` -/

#print Blanc.V4.ManagerRooted
#print Blanc.Chain.Rooted
-- The account as its creation leaves it: the deployed runtime, the owner's slot alone, empty
-- transient storage.
#print Blanc.Chain.Fresh
-- Reads three of the point's labels: never undone, no frame of the account open, not scheduled
-- for deletion.
#print Blanc.Chain.Quiet
#print Blanc.V4.OwnerOnly
#check @Blanc.V4.managerCode

/-! ### "The manager is locked" -/

#print Blanc.V4.Locked

/-! ### The token premise, from `p` to `q` -/

-- An address, and how its balances are read from storage.
#print Blanc.Chain.Token
-- At every place after `p` up to `q`: a fall of the manager's balance is charged to a transfer the
-- manager is sending, and each balance query the manager decodes is answered truly.
#print Blanc.Chain.Token.HonestOn
#print Blanc.Chain.HonestArrival
-- The scan over the points that tracks the transfers in progress.
#print Blanc.Chain.scanBefore
#print Blanc.Chain.arrive

/-! ### The hash premise, from `p` to `q` -/

#print Blanc.V4.HashesApart
-- No two of: what the manager hashed from `p` to `q`, the listed preimages, and the manager's
-- constant preimages, give the same storage word.
#print Blanc.Chain.SlotsApart
#print Blanc.Chain.spanPre
#print Blanc.V4.listedPre

/-! ### The ether premise, from `p`'s block on -/

#print Jaune.History.EtherBelowFrom

/-! ### What is owed, and what is held -/

-- Claim tokens of the chosen holders, plus the accrued protocol fees, plus the chosen positions'
-- claims, all read from the manager's storage.
#print Blanc.V4.obligations
#print Blanc.V4.claimBalance
#print Blanc.V4.protocolFeesAccrued
#print Blanc.V4.owedToPosition
#print Blanc.V4.Pos
#print Blanc.V4.etherBalance

end Blanc.V4.Review
