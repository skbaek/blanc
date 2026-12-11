import Blanc.Uniswap.V4.Proof.FeesOwedMoments
import Blanc.Uniswap.V4.Proof.FeesAccrueUndisturbed
import Blanc.Uniswap.V4.Headline.WithdrawalPays

/-!
# Where the withdrawal's removal is among the moments through the transaction

`v4_withdrawal_pays_headline` names the removal as the moment `count` moments after the reading at
the end of block `readAt`, among `momentsThrough`. The reading is the moment at `blockEndPlace`
(`momentsOnPool_blockEndPlace`), inside the history's moments; an operation on the pool in what
the transaction's call did comes after every moment of the history and of the block so far.

* `opsOf_eq_opsAmong`: the operations `opsOf` lists are the headline's `opsAmong`.
* `removal_in_momentsThrough`: an operation on the pool in the transaction's call is some number
  of moments after the reading.
* `removal_place_of_liquidityCall`: the first clause of the withdrawal's payment, from the
  position manager's one liquidity call being such an operation.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4

/-- The operations on a pool `opsOf` lists are those of the headline's `opsAmong`. -/
theorem opsOf_eq_opsAmong (key : PoolKey) (items : List Item) :
    opsOf key items = opsAmong items key :=
  rfl

/-- **An operation of the transaction's call is some moments after the reading.** For the reading
at the end of block `readAt`, from the end of block `k` on: an operation on the pool among what the
transaction's call did is the moment `count` moments after the reading, for some `count`. -/
theorem removal_in_momentsThrough {hist : History} {key : PoolKey} {k readAt : Nat}
    (le : k ≤ readAt) (inHist : readAt < hist.runs.length)
    {landing : BlockInProgress hist} {execution : TopLevel.Execution} {removal : PoolOp}
    (member : removal ∈ opsOf key [executionDid execution]) :
    ∃ count, (momentsThrough hist key k landing execution)[blockEndPlace hist key k readAt + count]? =
      some (.op removal) := by
  have atPlace := momentsOnPool_blockEndPlace hist key k readAt le inHist
  have placeLt : blockEndPlace hist key k readAt < (momentsOnPool hist key k).length :=
    (List.getElem?_eq_some_iff.mp atPlace).1
  obtain ⟨j, atJ⟩ := List.mem_iff_getElem?.mp member
  have jLt : j < (opsOf key [executionDid execution]).length := (List.getElem?_eq_some_iff.mp atJ).1
  refine ⟨(momentsOnPool hist key k).length - blockEndPlace hist key k readAt +
    (opsOf key (didSoFar landing)).length + j, ?_⟩
  unfold momentsThrough
  rw [← opsOf_eq_opsAmong, opsOf_append, List.map_append, List.getElem?_append_right (by omega),
    List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map,
    show blockEndPlace hist key k readAt + ((momentsOnPool hist key k).length -
      blockEndPlace hist key k readAt + (opsOf key (didSoFar landing)).length + j) -
      (momentsOnPool hist key k).length - (opsOf key (didSoFar landing)).length = j by omega,
    List.getElem?_map, atJ]
  rfl

/-- **The removal among the moments**: the first clause of the withdrawal's payment
(`v4_withdrawal_pays_headline`). If the only liquidity call of the position manager's code in
`kept` is `liq`, and `liq` is an operation on the pool among what the transaction's call did, then
some number of moments after the reading at the end of block `readAt` is an operation `removal`,
and `liq` is it. -/
theorem removal_place_of_liquidityCall {hist : History} {key : PoolKey} {k readAt : Nat}
    (le : k ≤ readAt) (inHist : readAt < hist.runs.length)
    {landing : BlockInProgress hist} {execution : TopLevel.Execution} {kept : Item} {liq : CallMade}
    (calls : liquidityCallsIn kept = [liq])
    (member : (⟨liq.call, liq.inside, liq.after⟩ : PoolOp) ∈ opsOf key [executionDid execution]) :
    ∃ (count : Nat) (removal : PoolOp),
      (momentsThrough hist key k landing execution)[blockEndPlace hist key k readAt + count]? =
        some (.op removal) ∧
      liquidityCallsIn kept = [⟨removal.call, removal.inside, removal.after⟩] := by
  obtain ⟨count, atCount⟩ := removal_in_momentsThrough le inHist (landing := landing) member
  exact ⟨count, _, atCount, calls⟩

end Blanc.V4.Headline
