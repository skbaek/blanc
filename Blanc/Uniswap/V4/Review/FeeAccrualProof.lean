import Blanc.Uniswap.V4.Proof.ModifyLiquidityGross
import Blanc.Uniswap.V4.Review.FeeAccrualCallBooks

/-! The v4 fee accrual statement (an internal step since 2026-12-05), proved on the recorded call view. -/

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Proof Blanc.Lift
open Blanc.Lift.UniswapV4.PoolManager

private theorem modifyLiquidity_tickGross_native : ModifyLiquidityTickGrossLaw := by
  intro hist block inHistory F n m prev listed separated retained frame finished sized start finish code sel
    key t pool tick initial final
  have selector := managerSelectorWord_of_selector (by decide) sel
  obtain ⟨p, rfl, sourcePool, sourcePosition, sourceLower, sourceUpper, distinct⟩ :=
    manager_modifyLiquidity_tickSeeds frame finished sized selector
  let T := frameHashes F ++ listed
  have apart : PreApart T := by
    apply separated.preApart
    intro pre member
    rcases List.mem_append.mp member with hashed | listed
    · obtain ⟨node, inFrame, atNode⟩ := List.mem_filterMap.mp hashed
      exact List.mem_append_left _ (List.mem_append_left _
        (spine_hashes_mem_managerHashed inHistory retained frame.runsAs node inFrame pre atNode))
    · exact List.mem_append_left _ (List.mem_append_right _ (Finset.mem_toList.mpr (List.mem_toFinset.mpr listed)))
  let lower := decide (tickPre (liquidityPos F).key (liquidityPos F).lo = tickPre key t)
  refine modifyLiquidity_tickGross_positive_of_stores frame finished sized selector finish start.mem code
    lower ?_ initial final
  intro w member store matched
  have kind := liquidity_store_tickGross_kind frame finished sized (sel.trans selModifyLiquidity_eq.symm)
    member store apart (fun _ h => List.mem_append_left _ h)
    (List.mem_append_left _ sourcePool) (List.mem_append_left _ sourcePosition)
    (List.mem_append_left _ sourceLower) (List.mem_append_left _ sourceUpper) distinct
    (List.mem_append_right _ pool) (List.mem_append_right _ tick) matched
  by_cases lo : tickPre (liquidityPos F).key (liquidityPos F).lo = tickPre key t
  · rw [ite_eq_left (show lower = true from decide_eq_true lo)]
    simpa only [ite_eq_left lo] using kind
  · rw [ite_eq_right (show lower ≠ true from fun h => lo (of_decide_eq_true h))]
    simpa only [ite_eq_right lo] using kind

theorem heldLiquidityKeepsTicks_native : HeldLiquidityKeepsTicks :=
  heldLiquidityKeepsTicks_of_modifyGross modifyLiquidity_tickGross_native

theorem v4_fee_growth_accrues_native : v4_fee_growth_accrues :=
  growth_accrues_of_by_range v4_fees_accrue_by_range_native liquidityOnlyInOrder_native heldLiquidityKeepsTicks_native

end Blanc.V4.Headline
