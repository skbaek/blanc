import Blanc.Uniswap.V4.Proof.WithdrawalJoinBooks
import Blanc.Uniswap.V4.Proof.WithdrawalJoinSites
import Blanc.Uniswap.V4.Headline.Integrity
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
  have poolW : Lp.poolKey W held.t = held.pool := (congrArg Pos.key positionSame).trans pool
  have liquidityW : Lp.liquidity W held.t = held.liquidity := liquiditySame.trans liquidity
  refine ⟨poolW, by rw [poolW]; exact quiet, ⟨by rw [ownerSame, owner]; exact nonzero, nonzero,
    Or.inl (by rw [ownerSame, owner])⟩, liquidityW ▸ atMost, liquidityW ▸ holds⟩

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

end Blanc.V4
