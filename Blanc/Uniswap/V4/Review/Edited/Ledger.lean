import Blanc.Uniswap.V4.Ledger

/-!
# EDITED COPY of three definitions, renamed to Uniswap's own vocabulary

For the Uniswap v4 restatement (user, 2026-12-04). The frozen tree calls what a liquidity
position is entitled to its "claim" (`Blanc.V4.claim`, with `Blanc.V4.fees` for the fee part).
Uniswap uses "claim" only for its ERC-6909 claim tokens, and speaks of what is **owed** to a
position: its principal, and its fees owed (`feesOwed` in v4's `Position.update`, `tokensOwed` in
v3). These copies take that vocabulary:

* `Blanc.V4.fees` becomes `feesOwedToPosition`;
* `Blanc.V4.claim` becomes `owedToPosition`;
* `Blanc.V4.obligations` is restated over them, under the same name.

Only the names and the comments differ: each copy equals its original by `rfl` (below).
`claimBalance`, the ERC-6909 claim-token balance, keeps its name.

**To adopt**: rename the originals in `Blanc/Uniswap/V4/Layout.lean` and `Ledger.lean` and drop
this file.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4

/-- **The fees owed to a position** in currency `c`: its uncollected fees, as the contract
computes them (`Blanc.CL.feesOwed`: the growth inside its range since its snapshot, times its
liquidity, over `2^128`, rounded down); zero unless `c` is one of its pool's currencies. -/
def feesOwedToPosition (w : World) (c : Address) (p : Pos) : Nat :=
  match p.key.side c with
  | none => 0
  | some i => Blanc.CL.feesOwed (feeGrowthInsideAt w p.key i p.lo p.hi) (positionLast w p i)
      (positionLiquidity w p)

/-- **What a position is owed** in currency `c`: its principal on that side, rounded down
(`Blanc.CL.principalDown`: what removing all its liquidity at the pool's price and tick credits),
plus the fees owed to it; zero unless `c` is one of its pool's currencies. -/
def owedToPosition (w : World) (c : Address) (p : Pos) : Nat :=
  match p.key.side c with
  | none => 0
  | some i =>
    Blanc.CL.principalDown i (positionLiquidity w p) p.lo p.hi (sqrtPrice w p.key) (tick w p.key) +
      feesOwedToPosition w c p

/-- **What the manager owes** in currency `c` at a world, to a set of holders and a set of
positions: the holders' claim tokens (its ERC-6909 balances), the accrued protocol fees as
stored, and what the positions are owed. -/
def obligations (w : World) (c : Address) (holders : Finset Address) (positions : Finset Pos) : Nat :=
  (∑ h ∈ holders, claimBalance w c h) + protocolFeesAccrued w c + (∑ x ∈ positions, owedToPosition w c x)

/-- The copies are the originals under other names. -/
theorem feesOwedToPosition_eq : feesOwedToPosition = Blanc.V4.fees := rfl
theorem owedToPosition_eq : owedToPosition = Blanc.V4.claim := rfl
theorem obligations_eq : obligations = Blanc.V4.obligations := rfl

end Blanc.V4.Headline
