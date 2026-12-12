import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinBooks
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalJoinSites
import Blanc.Composition.Uniswap.V4.Headline.Integrity
import Blanc.Chain.CodeHistoryPlaces

/-!
# The transaction-level join's position and code premises, from the headline's parts

The transaction-level join takes, at the world `W` where the transaction's call starts, the
position's pool, the sender's right to act on it, the amount at most its liquidity and the pool's
hook quiet at removal. (The contracts' code and the removal's words apart are in
`WithdrawalJoinSeeds` and `WithdrawalJoinPremises`.)

* `Lp.positionParts_of_same`: the pool, the sender's right, the amount and the hook at `W`, from
  what is read (`ReadAtBlockEnds`), what is sent (`SendsAs`) and the position being at `W` as read
  (`SamePosition`, the conclusion of integrity's `v4_position_kept_throughout`).
* `Lp.subscriberAt_of_same`: the position's subscriber flag at `W` is the one read.
* `Lp.ticksLive_of_relOn`: T3 part 4, both ticks still referenced where the removal returns, from
  the books related there over preimages that list the position's.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof

/-- **The position's parts at the world the transaction's call starts in.** The position is held
as read at the end of block `readAt` (`ReadAtBlockEnds`), the sender asks for at most its
liquidity (`SendsAs`), and the position is at `W` what it was there (`SamePosition`). Then at `W`
the pool is the one read, its hook has no callback at removal time, the owner read may act on the
position, the amount is at most its liquidity, and it holds liquidity. -/
theorem Lp.positionParts_of_same {hist : History} {freshAt posmFreshAt readAt : Nat}
    {held : Holding} {ask : Ask} {W : World}
    (read : ReadAtBlockEnds hist freshAt posmFreshAt readAt held)
    (atMost : ask.amount ≤ held.liquidity)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) W) :
    Lp.poolKey W held.t = held.pool ∧ Lp.NoRemovalHook (Lp.poolKey W held.t) ∧
      Lp.ApprovedOrOwner W held.owner held.t ∧ ask.amount ≤ Lp.liquidity W held.t ∧
      0 < Lp.liquidity W held.t := by
  obtain ⟨-, ⟨inHist, nonzero, owner, pool, liquidity, -⟩, holds, quiet, -⟩ := read
  obtain ⟨ownerSame, positionSame, liquiditySame, -⟩ := same inHist
  have ownerW : Lp.ownerAt W.state held.t = held.owner := ownerSame.trans owner
  have poolW : Lp.poolKey W held.t = held.pool := (congrArg Pos.key positionSame).trans pool
  have liquidityW : Lp.liquidity W held.t = held.liquidity := liquiditySame.trans liquidity
  refine ⟨poolW, by rw [poolW]; exact quiet, ⟨ownerW ▸ nonzero, nonzero,
    Or.inl ownerW.symm⟩, liquidityW ▸ atMost, liquidityW ▸ holds⟩

/-- **The position's subscriber flag at the world the transaction's call starts in is the one
read**: it is held as read at the end of block `readAt` (`HeldAtBlockEnd`), and the position is at
`W` what it was there (`SamePosition`, whose fifth part is the flag). -/
theorem Lp.subscriberAt_of_same {hist : History} {readAt : Nat} {held : Holding} {W : World}
    (read : HeldAtBlockEnd hist readAt held)
    (same : ∀ inHist : readAt < hist.runs.length,
      SamePosition held.t (stateWorld hist.runs[readAt].post.state) W) :
    Lp.hasSubscriber W held.t = held.subscribed := by
  obtain ⟨inHist, -, -, -, -, subscribed⟩ := read
  exact (same inHist).2.2.2.2.1.trans subscribed

/-- **T3 part 4 from the books where the removal returns.** A removal of less than the position's
liquidity leaves it holding liquidity (`Lp.RemovedExactly.liquidity`); with the books related at
`after` over preimages listing the position's, both of its ticks are referenced there
(`position_ticks_of_relOn`). -/
theorem Lp.ticksLive_of_relOn {start after : World} {t : U256} {x : Nat} {S : List Bytes} {G : Ghost}
    (removed : Lp.RemovedExactly start t x after) (related : RelOn S after G)
    (listed : ∀ pre ∈ (Lp.position start t).readPre, pre ∈ S)
    (less : x < Lp.liquidity start t) : Lp.TicksLive start t after := by
  have positive : 0 < positionLiquidity after (Lp.position start t) := by
    exact Nat.lt_of_lt_of_eq (Nat.sub_pos_of_lt less) removed.liquidity.symm
  have ticks := position_ticks_of_relOn related listed positive
  exact ⟨ticks.2.1.ne', ticks.2.2.ne'⟩

end Blanc.V4
