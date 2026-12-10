import Blanc.Uniswap.V4.Proof.WithdrawalJoinBooks
import Blanc.Uniswap.V4.Proof.WithdrawalJoinSites
import Blanc.Uniswap.V4.Headline.Integrity
import Blanc.Chain.CodeHistoryPlaces

/-!
# The transaction-level join's position and code premises, from the headline's parts

The transaction-level join takes the manager's code where the transaction lands and, at the world
`W` where the transaction's call starts, the position's pool, the sender's right to act on it,
the amount at most its liquidity, the pool's hook quiet at removal and the removal's words apart.

* `Lp.managerInPlace_of_landing`: the manager's code where the transaction lands, from the history
  premises of the ether solvency headline and the hash premise as read.
* `Lp.positionParts_of_same`: the pool, the sender's right, the amount and the hook at `W`, from
  what is read (`ReadAtBlockEnds`), what is sent (`SendsAs`) and the position being at `W` as read
  (`SamePosition`, the conclusion of integrity's `v4_position_kept_throughout`).
* `Lp.wordsApart_of_landing`: the removal's words apart, given the two bitmap words' preimages
  among the seeds.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.UniswapV4 Headline Proof

/-- **The manager's code is in place where the block's next transaction lands.** From the
history's forks, the manager fresh at `freshAt`, the ether in existence fitting from then on, and
the hash premise as read (which keeps what the manager hashed in the history apart). -/
theorem Lp.managerInPlace_of_landing {hist : History} {freshAt readAt : Nat}
    {landing : BlockInProgress hist} {held : Holding} {attempted : Item}
    (forks : UnderManagerForks hist) (fresh : FreshAtBlockEnd hist freshAt)
    (fits : EtherFitsFrom hist (freshAt + 1)) (inHist : readAt < hist.runs.length)
    (apart : SlotsApartAsRead hist readAt landing held attempted) :
    landing.state.getCode manager = managerCode := by
  have apartRead := (apart inHist).1
  unfold ManagerSlotsApart AccountSlotsApart at apartRead
  have preApart := SlotsApart.preApart hist apartRead fun x member =>
    List.mem_append_right _ (List.mem_append_right _ member)
  have apartSeeds : PreApart (managerHashed hist ++ [] ++ constantPres) := by
    refine preApart_sub preApart fun x member => ?_
    rcases List.mem_append.mp member with member | member
    · rw [List.append_nil, managerHashed_eq] at member
      exact List.mem_append_left _ (List.mem_append_left _ member)
    · exact List.mem_append_right _ (List.mem_append_right _ member)
  have now := (blockEtherAt_historyEnd forks fresh fits (fun x member => member) apartSeeds).1
  have noGas : landing.block.rules.stateGas = none := (managerForks_rules landing.fork_mem).1
  have joined := runRecorded_joined landing.preRan landing.txsRan
  exact ((body_code_propagates (a := manager) (code := managerCode) 0 noGas joined).fromStart
    now).2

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

/-- **The removal's words are apart at the world the transaction's call starts in**, from the
books of `Lp.joinBooks_of_landing` (its seeds list the position's words and are apart with the
constants), the position holding liquidity there, and the two bitmap words' preimages among the
seeds. -/
theorem Lp.wordsApart_of_landing {hist : History} {landing : BlockInProgress hist}
    {execution : TopLevel.Execution} {t : U256} {Gh : Ghost}
    (related : RelOn (Lp.landingSeeds landing execution execution.running.state.world t)
      execution.running.state.world Gh)
    (listed : ∀ pre ∈ (Lp.position execution.running.state.world t).readPre,
      pre ∈ Lp.landingSeeds landing execution execution.running.state.world t)
    (holds : 0 < Lp.liquidity execution.running.state.world t)
    (preApart : PreApart
      (Lp.landingSeeds landing execution execution.running.state.world t ++ constantPres))
    (lowerBitmap : bitmapPre (Lp.poolKey execution.running.state.world t)
      (PoolManager.flipWordPos
        (PoolManager.intW (Lp.position execution.running.state.world t).lo.val)
        (PoolManager.intW (Lp.poolKey execution.running.state.world t).tickSpacing.val)).toInt ∈
          Lp.landingSeeds landing execution execution.running.state.world t)
    (upperBitmap : bitmapPre (Lp.poolKey execution.running.state.world t)
      (PoolManager.flipWordPos
        (PoolManager.intW (Lp.position execution.running.state.world t).hi.val)
        (PoolManager.intW (Lp.poolKey execution.running.state.world t).tickSpacing.val)).toInt ∈
          Lp.landingSeeds landing execution execution.running.state.world t) :
    Lp.WordsApart execution.running.state.world t :=
  Lp.wordsApart_of_books related listed holds preApart lowerBitmap upperBitmap

end Blanc.V4
