import Blanc.Composition.Uniswap.V4.Proof.MintBase
import Blanc.Composition.Uniswap.V4.Proof.IntegrityBlockCarry

/-!
# The owner-and-record invariant of the mint window: its statement, base and conclusion

Goal `blanc-uniswap-line-v1`, brief `v4-mac-mintwindow-20261211`. The wrap-free route to the mint's
base case (`UnmintedEmptyFrom`, `Proof/AddsAsAsked.lean`): carry, over every block after
`posmFreshAt`, that a position of the position manager with liquidity has a token with an owner
whose record names that position (`PosmLiquidityOwned`). At the mint's `ALREADY_MINTED` check the
token `T` has no owner, so no position of the position manager at salt `T` holds liquidity there
(`liquidity_zero_of_unowned`).

This file holds the three parts that need no carry: the invariant, its base at the end of block
`posmFreshAt` from the user-approved premise (`posmLiquidityOwned_base`), its reading at an
unowned token (`liquidity_zero_of_unowned`), and that it reads only the two contracts' storage
(`posmLiquidityOwned_respect`, the form `block_books` asks).

**Not a node invariant.** The deployed burn clears the record and the owner *before* its
`modifyLiquidity` call removes the position's liquidity (`PosmFrameStores.owner`'s burn clause,
and `subscriber`'s note that the burn's last store follows the manager's call). Between the owner's
clearing and the manager's update the invariant is false, and the manager runs the pool's
`beforeRemoveLiquidity` hook there. A carry of `PosmLiquidityOwned` must therefore jump the burn's
manager call (as the integrity carry jumps calls with `KeptBy`), not descend into it with the
invariant at every node. See the worker report of 2026-12-12 for the full cost.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **A position of the position manager with liquidity has an owned token whose record names
it**: in world `w`, for every pool key, range and salt `s`, if the manager records liquidity for
`⟨key, Posm.addr, lo, hi, s⟩`, then token `s` has an owner and its record names that position. -/
def PosmLiquidityOwned (w : World) : Prop :=
  ∀ (key : PoolKey) (lo hi : TickIndex) (s : U256),
    positionLiquidity w ⟨key, Posm.addr, lo, hi, s⟩ ≠ 0 →
      Lp.owner w s ≠ 0 ∧ Lp.position w s = ⟨key, Posm.addr, lo, hi, s⟩

/-- **The base**: at the end of block `posmFreshAt` the manager holds no liquidity under the
position manager (`ManagerEmptyForPosmAt`), so the invariant holds there vacuously. -/
theorem posmLiquidityOwned_base {hist : History} {posmFreshAt : Nat}
    (empty : ManagerEmptyForPosmAt hist posmFreshAt) :
    ∃ inHist : posmFreshAt < hist.runs.length,
      PosmLiquidityOwned (stateWorld hist.runs[posmFreshAt].post.state) := by
  obtain ⟨inHist, zero⟩ := empty
  exact ⟨inHist, fun key lo hi s nonzero => absurd (zero key lo hi s) nonzero⟩

/-- **At an unowned token, no position of the position manager at its salt holds liquidity**:
where the invariant holds and token `s` has no owner (the minting's `Unminted` check), every
position `⟨key, Posm.addr, lo, hi, s⟩` has liquidity zero. -/
theorem liquidity_zero_of_unowned {w : World} (inv : PosmLiquidityOwned w) {s : U256}
    (unowned : Unminted s w) (key : PoolKey) (lo hi : TickIndex) :
    positionLiquidity w ⟨key, Posm.addr, lo, hi, s⟩ = 0 :=
  Classical.byContradiction fun nonzero => (inv key lo hi s nonzero).1 unowned

/-- **The invariant reads only the two contracts' storage**: the manager's position words, and the
position manager's owner, record and filed-key words. -/
theorem posmLiquidityOwned_respect : BooksRespect PosmLiquidityOwned := by
  intro w w' same inv key lo hi s nonzero
  have liq : positionLiquidity w' ⟨key, Posm.addr, lo, hi, s⟩ =
      positionLiquidity w ⟨key, Posm.addr, lo, hi, s⟩ := by
    unfold positionLiquidity
    rw [same.2]
  rw [liq] at nonzero
  rw [same.owner, same.position]
  exact inv key lo hi s nonzero

end Blanc.V4.Proof
