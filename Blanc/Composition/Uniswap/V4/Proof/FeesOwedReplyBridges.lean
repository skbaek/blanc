import Blanc.Uniswap.V4.Proof.FeesOwedProof
import Blanc.Composition.Uniswap.V4.Headline.IntegrityAdditions
import Blanc.Composition.Uniswap.V4.Headline.Withdrawal

/-!
# The fees a liquidity call reports, in the integrity headlines' terms

The fee statement (`v4_fees_owed_headline_native`, and `feesOwed_of_momentChain` for any chain of
moments) speaks of `PoolOp.feesReported` and of `feesOwed` at a position; F7 (`f7_reply_noShare`,
`modifyLiquidity_feesOwed`) speaks of `liquidityReturned`, `feesOwedToPosition` and
`hookMayAdjust`; the additions and removals headlines (`FeesSettled`, `FeesSettledOnRemoval`,
`Charged`, `Credited`) speak of `feesReported out`, `Lp.feesOwed` and `HookTakesNoShare`. This
file joins them.

* `Lp.feesOwed_eq_feesOwed`, `Lp.feesOwed_eq_feesOwedToPosition`: the three readings of the fees
  owed to a position agree, for a pool with two currencies.
* `feesReported_of_poolOp`, `liquidityReturned_of_exit`: the reply's second word, three ways.
* `not_hookMayAdjust_of_noShare`, `not_hookMayAdjust_of_removal`: a hook that can take no share
  (`HookTakesNoShare`, or the after-remove returns-delta bit clear) may not adjust the deltas.
* `feesReported_eq_lpFeesOwed`: the history-level instance. A successful liquidity call on a
  position among the moments of its pool reports, on each side, `Lp.feesOwed` where it reads the
  pool, as `FeesSettled` and `FeesSettledOnRemoval` state it.
* `feesReported_eq_lpFeesOwed_of_chain`: the same over any chain of moments from a fresh manager.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

/-! ## 1. The fees owed, three ways -/

/-- **The fees owed to the position a token names are the fee statement's**, for a pool with two
currencies. -/
theorem Lp.feesOwed_eq_feesOwed {w : World} {t : U256} (side : Side)
    (distinct : (Lp.poolKey w t).currency0 ≠ (Lp.poolKey w t).currency1) :
    Lp.feesOwed w t side.idx = feesOwed w (Lp.position w t) side := by
  rw [feesOwed_eq_fees (x := Lp.position w t) distinct]
  have sided : (Lp.position w t).key.side (sideCurrency (Lp.position w t).key side.idx) =
      some side.idx := side_sideCurrency distinct side.idx
  unfold feesOwedToPosition Lp.feesOwed
  rw [sided]

/-- **The fees owed to the position a token names are F7's**, on side `i`, for a pool with two
currencies. -/
theorem Lp.feesOwed_eq_feesOwedToPosition {w w' : World} {t : U256} (i : Fin 2)
    (distinct : (Lp.poolKey w' t).currency0 ≠ (Lp.poolKey w' t).currency1) :
    feesOwedToPosition w (sideCurrency (Lp.poolKey w' t) i) (Lp.position w' t) =
      Blanc.CL.feesOwed (feeGrowthInsideAt w (Lp.poolKey w' t) i (Lp.position w' t).lo
        (Lp.position w' t).hi) (positionLast w (Lp.position w' t) i)
        (positionLiquidity w (Lp.position w' t)) := by
  have sided : (Lp.position w' t).key.side (sideCurrency (Lp.poolKey w' t) i) = some i :=
    side_sideCurrency distinct i
  unfold feesOwedToPosition
  rw [sided]
  rfl

/-! ## 2. The reply's second word -/

/-- **What the fee statement says a call reports is what its reply reports**, when the reply is
`out`. -/
theorem feesReported_of_poolOp {op : PoolOp} {side : Side} {v : Int} {out : Bytes}
    (reported : op.feesReported side = some v) (reply : replyBytes? op.call.result = some out) :
    feesReported out side = v := by
  unfold PoolOp.feesReported at reported
  rw [reply] at reported
  dsimp only at reported
  split at reported
  · exact Option.some.inj reported
  · cases reported

/-- **What F7 says a frame returns is what its reply reports**: word 1, on side `side.idx`. -/
theorem liquidityReturned_of_exit {F : Frame.Run.Node} {out : Bytes} {sf}
    (exit : F.exit = .ok (.finished out sf)) (side : Side) :
    liquidityReturned F 1 side.idx = feesReported out side := by
  unfold liquidityReturned feesReported
  rw [exit]

/-! ## 3. The hook's share -/

/-- **A hook that can take no share of the call may not adjust the deltas**, for the figure the
call asks for. -/
theorem not_hookMayAdjust_of_noShare {F : Frame.Run.Node} {figure : Nat}
    (asked : liquidityAsked F = figure) (noShare : HookTakesNoShare (frameKey F) figure) :
    ¬ hookMayAdjust F := by
  rintro ⟨-, -, bit⟩
  unfold HookTakesNoShare at noShare
  by_cases pos : 0 < figure
  · have askedPos : 0 < liquidityAsked F := by rw [asked]; exact_mod_cast pos
    simp only [pos, ↓reduceIte] at noShare
    simp only [askedPos, ↓reduceIte, noShare, Bool.false_eq_true] at bit
  · have askedNonpos : ¬ 0 < liquidityAsked F := by rw [asked]; exact_mod_cast pos
    simp only [pos, ↓reduceIte] at noShare
    simp only [askedNonpos, ↓reduceIte, noShare, Bool.false_eq_true] at bit

/-- **A removal whose hook has the after-remove returns-delta bit clear: the hook may not adjust
the deltas.** -/
theorem not_hookMayAdjust_of_removal {F : Frame.Run.Node} (asked : liquidityAsked F ≤ 0)
    (noShare : hookHas (frameKey F).hooks 0 = false) : ¬ hookMayAdjust F := by
  rintro ⟨-, -, bit⟩
  simp only [Int.not_lt.mpr asked, ↓reduceIte, noShare, Bool.false_eq_true] at bit

/-! ## 4. The fees reported, in the integrity headlines' terms -/

/-- **A liquidity call among the moments reports `Lp.feesOwed`**, on each side: under the fee
statement's premises (the manager fresh at the end of block `freshAt`, the position's words apart),
a successful liquidity call on position `x` among the moments of its pool, with reply `out`,
reports the fees owed, where it reads the pool, to the position token `t` names there, when that
is `x` and the pool has two currencies. This is the first clause of `FeesSettled` and of
`FeesSettledOnRemoval`, with `op` the manager's liquidity call. -/
theorem feesReported_eq_lpFeesOwed {hist : History} (forks : UnderManagerForks hist) {x : Pos}
    {freshAt : Nat} (fresh : FreshAtBlockEnd hist freshAt)
    (separated : NoSlotCollision hist x.readPre.toFinset) {place : Nat} {op : PoolOp}
    (atPlace : (momentsOnPool hist x.key freshAt)[place]? = some (.op op))
    (named : op.IsLiquidityCallOn x) {out : Bytes} (reply : replyBytes? op.call.result = some out)
    {t : U256} (record : Lp.position op.reads t = x)
    (distinct : x.key.currency0 ≠ x.key.currency1) (side : Side) :
    feesReported out side = Lp.feesOwed op.reads t side.idx := by
  subst record
  have reported := (v4_fees_owed_headline_native hist forks (Lp.position op.reads t) side freshAt
    fresh (managerHashesApart_iff.mpr separated)).2.1 place op atPlace named
  rw [feesReported_of_poolOp reported reply, Lp.feesOwed_eq_feesOwed side distinct]
  rfl

/-- **A liquidity call in any chain of moments reports `Lp.feesOwed`**: `feesReported_eq_lpFeesOwed`
over a chain of moments from a fresh manager (`feesOwed_of_momentChain`), the form a chain through
a block in progress takes. -/
theorem feesReported_eq_lpFeesOwed_of_chain {S : List Bytes} {key : PoolKey}
    {moments : List Moment} {s₀ : State} {wEnd : World} (hfresh : FreshManager s₀)
    (apart : PreApart (S ++ constantPres)) (chain : MomentChain S key (stateWorld s₀) moments wEnd)
    {place : Nat} {op : PoolOp} (atPlace : moments[place]? = some (.op op)) {t : U256}
    (keyed : (Lp.position op.reads t).key = key)
    (listed : ∀ b ∈ (Lp.position op.reads t).readPre, b ∈ S)
    (named : op.IsLiquidityCallOn (Lp.position op.reads t)) {out : Bytes}
    (reply : replyBytes? op.call.result = some out)
    (distinct : (Lp.poolKey op.reads t).currency0 ≠ (Lp.poolKey op.reads t).currency1)
    (side : Side) :
    feesReported out side = Lp.feesOwed op.reads t side.idx := by
  have reported := (feesOwed_of_momentChain hfresh apart chain keyed listed side).2.1 place op
    atPlace named
  rw [feesReported_of_poolOp reported reply, Lp.feesOwed_eq_feesOwed side distinct]
  rfl

end Blanc.V4.Headline
