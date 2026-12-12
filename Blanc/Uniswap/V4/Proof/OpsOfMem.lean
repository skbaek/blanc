import Blanc.Chain.EverywhereByMem
import Blanc.Uniswap.V4.Proof.FeesOwedMoments

/-!
# Uniswap v4: an operation on a pool is a call of what was done

An operation on a pool, among those of a list of items (`opsOf`) or of a block (`opsIn`), is a call
item of what was done, nested calls included (`everywhere`), that is an operation on the pool
(`isOpOn`); and each such call item is one (`mem_opsOf`, `mem_opsIn`). The order of effect
(`inEffectOrder`) moves some calls but lists the same items (`mem_everywhereBy`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline

/-- **An operation on the pool among a list's items is a call of what they did that is an
operation on the pool, and each such call is one.** -/
theorem mem_opsOf {key : PoolKey} {items : List Item} {op : PoolOp} :
    op ∈ opsOf key items ↔
      Item.call op.call op.inside op.after ∈ everywhere items ∧ isOpOn key op.call = true := by
  unfold opsOf opsAmong inEffectOrder
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, member, picked⟩
    cases x with
    | step _ => cases picked
    | call made inside after =>
      dsimp only at picked
      by_cases isOp : isOpOn key made = true
      · rw [ite_eq_left isOp, Option.some.injEq] at picked
        subst picked
        exact ⟨(mem_everywhereBy takesEffectLate _ _).mp member, isOp⟩
      · rw [ite_eq_right isOp] at picked
        cases picked
  · rintro ⟨member, isOp⟩
    refine ⟨.call op.call op.inside op.after, (mem_everywhereBy takesEffectLate _ _).mpr member, ?_⟩
    dsimp only
    rw [ite_eq_left isOp]

/-- **An operation on the pool in a block is a call of what the block did that is an operation on
the pool, and each such call is one.** -/
theorem mem_opsIn {cfg : ChainConfig} {block : Block.Run cfg} {key : PoolKey} {op : PoolOp} :
    op ∈ opsIn block key ↔
      Item.call op.call op.inside op.after ∈ everywhere (blockDid block) ∧ isOpOn key op.call = true := by
  rw [opsIn_eq_opsOf]
  exact mem_opsOf

end Blanc.V4.Proof
