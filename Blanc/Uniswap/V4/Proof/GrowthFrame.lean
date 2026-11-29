import Blanc.Uniswap.V4.Proof.SegmentDispatch
import Blanc.Uniswap.V4.Proof.GrowthFrameQuiet

/-! Assemble the fee-growth frame from the selectors permitted by the actual runtime. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4.PoolManager

/-- The cases of the growth frame by selector: the proved groups (the read-only group, the ERC-6909
permissions, clear, the two plain configuration setters, the ERC-6909 transfers, the two pool fee
setters, protocol fee collection, sync, settle, settleFor, take, donate, initialize, ERC-6909 mint
and burn), then the three still owed: `swap`, `modifyLiquidity` and `unlock`. -/
private def growthCase (sel : U256) : Bool :=
  decide (GetterSelector sel.toNat) || decide (ClaimPermissionSelector sel.toNat) ||
    sel == Nat.toU256 0x80f0b44c || sel == Nat.toU256 0x2d771389 || sel == Nat.toU256 0xf2fde38b ||
    sel == Nat.toU256 0x095bcdb6 || sel == Nat.toU256 0xfe99049a ||
    sel == Nat.toU256 0x7e87ce7d || sel == Nat.toU256 0x52759651 ||
    sel == Nat.toU256 0x8161b874 || sel == Nat.toU256 0xa5841194 ||
    sel == Nat.toU256 0x11da60b4 || sel == Nat.toU256 0x3dd45adb || sel == Nat.toU256 0x0b0d9c09 ||
    sel == Nat.toU256 0x234266d7 || sel == Nat.toU256 0x6276cbbe ||
    sel == Nat.toU256 0x156e29f6 || sel == Nat.toU256 0xf5298aca ||
    sel == Nat.toU256 0xf3cd914c || sel == Nat.toU256 0x5a6bcfda || sel == Nat.toU256 0x48c89491

/-- Every selector the deployed dispatcher accepts falls under one of the cases. -/
private theorem managerSelectors_growthCase : managerSelectors.all growthCase = true := by
  decide +kernel

/-- **The growth frame, from its three open cases.** Every other deployed selector is proved: a
segment of `swap`, `modifyLiquidity` or `unlock` is all that can still move the growth inside a
listed range outside an update segment. -/
theorem growthFrame_of_cases
    (swapCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c →
      GrowthFrameAt F)
    (modifyCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda →
      GrowthFrameAt F)
    (unlockCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0x48c89491 →
      GrowthFrameAt F) : GrowthFrame := by
  intro F S prev n m G frame finished static sized
  have kind := List.all_eq_true.mp managerSelectors_growthCase _ (manager_frame_dispatch frame finished sized).2
  have covered : GrowthFrameAt F := by
    simp only [growthCase, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at kind
    rcases kind with ((((((((((((((((((((getter | perm) | clear) | controller) | owner) | claimTransfer) |
      claimTransferFrom) | feeProto) | feeLP) | collectFees) | sync) | settle) | settleFor) | take) | donate) |
      init) | mint) | burn) | swap) | modify) | unlock)
    · rw [managerSelectorWord_toNat] at getter
      exact growthFrameAt_getter getter
    · rw [managerSelectorWord_toNat] at perm
      exact growthFrameAt_claimPermission perm
    · exact growthFrameAt_clear clear
    · exact growthFrameAt_config .setProtocolFeeController controller
    · exact growthFrameAt_config .transferOwnership owner
    · refine growthFrameAt_claimTransfer (Or.inl ?_)
      rw [← managerSelectorWord_toNat, claimTransfer, U256.toNat_toU256_of_lt (by decide)]
    · refine growthFrameAt_claimTransfer (Or.inr ?_)
      rw [← managerSelectorWord_toNat, claimTransferFrom, U256.toNat_toU256_of_lt (by decide)]
    · exact growthFrameAt_setProtocolFee feeProto
    · exact growthFrameAt_updateDynamicLPFee feeLP
    · exact growthFrameAt_collectProtocolFees collectFees
    · exact growthFrameAt_sync sync
    · exact growthFrameAt_settlement (Or.inl settle)
    · exact growthFrameAt_settlement (Or.inr settleFor)
    · exact growthFrameAt_take take
    · refine growthFrameAt_donate ?_
      rw [← managerSelectorWord_toNat, donate, U256.toNat_toU256_of_lt (by decide)]
    · exact growthFrameAt_initialize init
    · refine growthFrameAt_claimMintBurn (Or.inl ?_)
      rw [← managerSelectorWord_toNat, mint, U256.toNat_toU256_of_lt (by decide)]
    · refine growthFrameAt_claimMintBurn (Or.inr ?_)
      rw [← managerSelectorWord_toNat, burn, U256.toNat_toU256_of_lt (by decide)]
    · exact swapCase F swap
    · exact modifyCase F modify
    · exact unlockCase F unlock
  exact covered S prev n m G frame finished static sized

/-- **The growth frame, from its two open cases** `swap` and `modifyLiquidity`. -/
theorem growthFrame_of_swap_modify
    (swapCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0xf3cd914c →
      GrowthFrameAt F)
    (modifyCase : ∀ F : Frame.Run.Node, managerSelectorWord F.start.context = Nat.toU256 0x5a6bcfda →
      GrowthFrameAt F) : GrowthFrame :=
  growthFrame_of_cases swapCase modifyCase growthFrameAt_unlockCase

end Blanc.V4.Proof
