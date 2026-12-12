import Blanc.Composition.Uniswap.V4.Proof.WithdrawalLiquidityKept
import Blanc.Uniswap.V4.Proof.WithdrawalBooks
import Blanc.Uniswap.V4.Proof.SolvencyTokenProof

/-!
# T3 part 4: both ticks are still referenced when liquidity remains

Goal `blanc-uniswap-line-v1`, T3, `Lp.WithdrawalKeeps` part 4 (`ticksLive`). If the removal of `x`
leaves liquidity (`x < L`), neither tick of the position's range is cleared: the position still
holds `L - x > 0` where the removal returns (`Lp.RemovedExactly.liquidity`), and the manager's
books there (`RelOn` over preimages that list the position's, `Pos.readPre`) say each tick's gross
liquidity covers every live position's liquidity (`PositionBooked.lowerGross`, `upperGross`).

The books are read where the removal returns. The solvency carry holds them there: the token
state at the removal's receipt (`negativeRemoval_keeps_tokenState`, `TokenState` carries
`RelOn`). `Lp.ticksLive_of_tokenState` takes them in that form.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Proof

/-- **Both ticks are still referenced**, from the books where the removal returns: the removal
left the position `L - x > 0`, and the books say each tick's gross covers it. -/
theorem Lp.ticksLive_of_relOn {W after : World} {t : U256} {x : Nat} {S : List Bytes} {G : Ghost}
    (removed : Lp.RemovedExactly W t x after) (books : RelOn S after G)
    (listed : ∀ y ∈ (Lp.position W t).readPre, y ∈ S) (remains : x < Lp.liquidity W t) :
    Lp.TicksLive W t after := by
  have holds : 0 < positionLiquidity after (Lp.position W t) := by
    exact Nat.lt_of_lt_of_eq (Nat.sub_pos_of_lt remains) removed.liquidity.symm
  have booked := positionBooked_of_relOn books listed holds
  exact ⟨Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le holds booked.lowerGross.1),
    Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le holds booked.upperGross.1)⟩

/-- **T3 part 4, from the token state where the removal returns** (the solvency carry's form). -/
theorem Lp.ticksLive_of_tokenState {W after : World} {t : U256} {x : Nat} {S : List Bytes}
    {c : Token} {U : Int} {K : Nat}
    (removed : Lp.RemovedExactly W t x after) (state : TokenState S c U after K)
    (listed : ∀ y ∈ (Lp.position W t).readPre, y ∈ S) :
    x < Lp.liquidity W t → Lp.TicksLive W t after := by
  obtain ⟨_, _, G, books, _⟩ := state
  exact Lp.ticksLive_of_relOn removed books listed

end Blanc.V4.Headline
