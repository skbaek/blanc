import Blanc.Composition.Uniswap.V4.Proof.ConductGivesUndisturbed
import Blanc.Composition.Uniswap.V4.Headline.WithdrawalPays

/-!
# The conduct connector, read over the moments through the withdrawal

The withdrawal-pays statement (`Headline/WithdrawalPays.lean`) concludes `Undisturbed` over
`momentsThrough`: the moments of the history (`momentsOnPool`), then the pool's operations in the
block in progress before the transaction and in what the transaction's call did and kept.
`v4_conduct_gives_undisturbed` speaks of `momentsOnPool` only, which is a prefix of it.

* `undisturbed_append_left`: over a prefix, `Undisturbed` reads the same in the longer list.
* `undisturbed_append`: `Undisturbed` over a join, from the part in the first list and the part in
  the second.
* `conduct_gives_undisturbed_through`: the one conduct premise gives `Undisturbed` over
  `momentsThrough` for every count that stays within the history's moments.

What it does not give is the part in the block in progress and in the transaction before the
removal; with `undisturbed_append`, that is all that is left for `PaidFromReading`'s part 2.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **Over a prefix, `Undisturbed` reads the same in the longer list.** -/
theorem undisturbed_append_left {A B : List Moment} {x : Pos} {place count : Nat}
    (inA : Undisturbed A x place count) (within : place + count ≤ A.length) :
    Undisturbed (A ++ B) x place count := by
  intro between op le lt at_ liquidityCall
  rw [List.getElem?_append_left (by omega)] at at_
  exact inA between op le lt at_ liquidityCall

/-- **`Undisturbed` over a join**: the moments from `place` to the end of the first list, and the
first `place + count − A.length` moments of the second. -/
theorem undisturbed_append {A B : List Moment} {x : Pos} {place count : Nat}
    (inA : Undisturbed A x place (A.length - place)) (inB : Undisturbed B x 0 (place + count - A.length)) :
    Undisturbed (A ++ B) x place count := by
  intro between op le lt at_ liquidityCall
  by_cases first : between < A.length
  · rw [List.getElem?_append_left first] at at_
    exact inA between op le (by omega) at_ liquidityCall
  · rw [List.getElem?_append_right (by omega)] at at_
    exact inB (between - A.length) op (Nat.zero_le _) (by omega) at_ liquidityCall

end Blanc.V4.Proof

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- **The one conduct premise gives `Undisturbed` over the moments through the withdrawal, as far
as the history's moments go.** With the premises of `v4_conduct_gives_undisturbed`, for any block
in progress and any run of a transaction, no liquidity call on the position is among the `count`
moments of `momentsThrough` from the end of block `readAt`, for every `count` that stays within
`momentsOnPool`. -/
theorem conduct_gives_undisturbed_through (hist : History) (freshAt posmFreshAt readAt : Nat)
    (t : U256) (read : World) (forks : UnderManagerForks hist)
    (placed : ContractsInPlaceBy hist freshAt posmFreshAt readAt)
    (existing : ExistsAtBlockEnd hist readAt t read) (quiet : OwnersSideQuietAfter hist readAt read t)
    (noZero : ∀ blk ∈ hist.runs.drop (readAt + 1), NoCallFromZero (blockDid blk))
    (slots : PositionSlotsApart hist read t (Lp.owner read t))
    (callers : CallersSlotsApart hist readAt read t)
    (landing : BlockInProgress hist) (execution : TopLevel.Execution) (count : Nat)
    (within : blockEndPlace hist (Lp.position read t).key freshAt readAt + count ≤
      (momentsOnPool hist (Lp.position read t).key freshAt).length) :
    Undisturbed (momentsThrough hist (Lp.position read t).key freshAt landing execution)
      (Lp.position read t) (blockEndPlace hist (Lp.position read t).key freshAt readAt) count := by
  obtain ⟨⟨inHist, rfl⟩, observed⟩ := existing
  exact undisturbed_append_left
    (v4_conduct_gives_undisturbed_proved hist freshAt posmFreshAt readAt t inHist forks placed observed
      quiet noZero slots callers count)
    within

end Blanc.V4.Headline
