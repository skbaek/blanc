import Blanc.Uniswap.V4.Proof.FeesOwedMoments

/-!
# A position's snapshot across operations that leave it alone

The additions and removals headlines (`FeesSettled`, `FeesSettledOnRemoval`) read a position's fee
snapshot after the request; F7 reads it at the end of the call's update segment. Between them the
manager may make its after-callback, and the hook's code may call the manager again. This file
gives the part of that join that the fee chain (`OpChain`) carries: across a chain of operations on
the pool none of which is a liquidity call on the position, the position's liquidity and its
snapshots stay what they were.

* `OpStep.position_untouched`: one operation on the pool that is not a liquidity call on the
  position keeps its liquidity and its snapshots.
* `OpChain.position_untouched`: so does a chain of such operations, with the quiet stretches
  between them.
-/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof

/-- **An operation on the pool that is not a liquidity call on a tracked position keeps the
position's liquidity and its snapshots**, from where it reads the pool to where it leaves it. -/
theorem OpStep.position_untouched {S : List Bytes} {key : PoolKey} {op : PoolOp} {wAfter : World}
    (st : OpStep S key op wAfter) {y : Pos} (keyed : y.key = key)
    (tracked : ∀ b ∈ y.readPre, b ∈ S) (untouched : ¬ op.IsLiquidityCallOn y) :
    positionLiquidity wAfter y = positionLiquidity op.reads y ∧
      ∀ i : Fin 2, positionLast wAfter y i = positionLast op.reads y i := by
  have isOp := of_decide_eq_true st.isOp
  rcases isOp.2.2.2.1 with swap | donate | modify
  · exact (st.onSwap swap).1 y keyed tracked
  · exact (st.onDonate donate).1 y keyed tracked
  · have other := (st.onModify modify).2.2.2.2.2 y keyed (fun named => untouched ⟨modify, named.symm⟩)
      tracked
    exact ⟨other.1, other.2.1⟩

/-- **A chain of operations on the pool none of which is a liquidity call on a tracked position
keeps the position's liquidity and its snapshots**, from the chain's start to its end. -/
theorem OpChain.position_untouched {S : List Bytes} {key : PoolKey} {w₁ w₂ : World}
    {ops : List PoolOp} (chain : OpChain S key w₁ w₂ ops) {y : Pos} (keyed : y.key = key)
    (tracked : ∀ b ∈ y.readPre, b ∈ S) (untouched : ∀ op ∈ ops, ¬ op.IsLiquidityCallOn y) :
    positionLiquidity w₂ y = positionLiquidity w₁ y ∧
      ∀ i : Fin 2, positionLast w₂ y i = positionLast w₁ y i := by
  induction chain with
  | quiet q => exact ⟨q.liq y keyed tracked, q.last y keyed tracked⟩
  | @step w₁ wAfter w₂ op rest q st _ ih =>
    obtain ⟨restLiq, restLast⟩ := ih fun o member => untouched o (List.mem_cons_of_mem _ member)
    obtain ⟨opLiq, opLast⟩ := st.position_untouched keyed tracked (untouched op List.mem_cons_self)
    refine ⟨restLiq.trans (opLiq.trans (q.liq y keyed tracked)), fun i => ?_⟩
    rw [restLast i, opLast i, q.last y keyed tracked i]

end Blanc.V4.Headline
