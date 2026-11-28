import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Uniswap.V4.Proof.SegmentGetterGroup
import Blanc.Uniswap.V4.Proof.SegmentClearDeployed

/-! Assemble manager accounting from the selectors permitted by the actual runtime. -/

namespace Blanc.V4.Proof

open Jaune Blanc.Lift.UniswapV4.PoolManager

private theorem selector_bound (cd : Bytes) : Blanc.Chain.calldataSelector cd < 2 ^ 32 := by
  unfold Blanc.Chain.calldataSelector
  have len : ((cd ++ List.replicate 4 0).take 4).length = 4 := by
    rw [List.length_take, List.length_append, List.length_replicate, Nat.min_eq_left (by omega)]
  obtain ⟨a, b, c, d, bytes⟩ := List.length_eq_four.mp len
  rw [bytes]
  change (Bytes.toU256.go 0 0 0 0 [0, 0, 0, 0, a, b, c, d]).toNat < _
  rw [Bytes.toU256_go_eight, UInt64.ofBytes_eq_halves]
  have widen (z : UInt32) : z.toUInt64.toNat = z.toNat := rfl
  simpa only [widen, show UInt32.ofBytes 0 0 0 0 = 0 from rfl, U256.toNat, U128.toNat,
    show (0 : UInt32).toUInt64 <<< 32 = 0 from rfl, UInt64.zero_or, Nat.zero_shiftLeft, Nat.zero_or,
    show (0 : UInt64).toNat = 0 from rfl] using (UInt32.toNat_lt (UInt32.ofBytes a b c d))

/-- The deployed selector word and the selector used by the ABI-level statements agree on every input. -/
theorem managerSelectorWord_toNat (ctx : CallContext) :
    (managerSelectorWord ctx).toNat = Blanc.Chain.calldataSelector ctx.calldata := by
  have bound := selector_bound ctx.calldata
  have word : managerSelectorWord ctx = Nat.toU256 (Blanc.Chain.calldataSelector ctx.calldata) :=
    calldataWord_shr_of_selector rfl bound
  rw [word, U256.toNat_toU256_of_lt (by omega)]

/-- Selectors left to verify after all twelve getters and clear. -/
def remainingSegmentSelectors : List U256 :=
  managerSelectors.filter (fun sel => !decide (GetterSelector sel.toNat) && sel != Nat.toU256 0x80f0b44c)

/-- Accounting for every remaining accepted selector suffices for every manager frame. -/
theorem segmentRules_of_remaining
    (remaining : ∀ F : Frame.Run.Node, ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
      managerSelectorWord F.start.context ∈ remainingSegmentSelectors → SegmentRulesAt F) :
    SegmentRulesDone := by
  intro F S prev n m G frame ok static sized start stop prior code apart fresh parse related
  by_cases getter : GetterSelector (managerSelectorWord F.start.context).toNat
  · rw [managerSelectorWord_toNat] at getter
    exact getterSelector_segmentRules getter S prev n m G frame ok static sized start stop prior code apart fresh parse related
  · by_cases clear : managerSelectorWord F.start.context = Nat.toU256 0x80f0b44c
    · exact segmentRulesAt_clear clear S prev n m G frame ok static sized start stop prior code apart fresh parse related
    · have mem := (manager_frame_dispatch frame ok sized).2
      have rest : managerSelectorWord F.start.context ∈ remainingSegmentSelectors :=
        List.mem_filter.mpr ⟨mem, Bool.and_eq_true_iff.mpr ⟨by simp only [getter, decide_false, Bool.not_false], bne_iff_ne.mpr clear⟩⟩
      exact remaining F frame ok sized rest S prev n m G frame ok static sized start stop prior code apart fresh parse related

end Blanc.V4.Proof
