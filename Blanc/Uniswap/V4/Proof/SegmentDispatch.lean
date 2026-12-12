import Blanc.Lift.UniswapV4.PoolManager.DispatchCoverage
import Blanc.Uniswap.V4.Proof.SegmentGetterGroup
import Blanc.Uniswap.V4.Proof.SegmentClearDeployed
import Blanc.Uniswap.V4.Proof.SegmentConfig
import Blanc.Uniswap.V4.Proof.SegmentClaimPermission
import Blanc.Uniswap.V4.Proof.ClaimMintBurnSegment
import Blanc.Uniswap.V4.Proof.SegmentClaimTransfer
import Blanc.Uniswap.V4.Proof.SegmentFeeConfig
import Blanc.Uniswap.V4.Proof.SegmentCollectProtocolFees
import Blanc.Uniswap.V4.Proof.SegmentSyncToken
import Blanc.Uniswap.V4.Proof.SegmentSettleCredit
import Blanc.Uniswap.V4.Proof.SegmentTake
import Blanc.Uniswap.V4.Proof.SegmentDonate
import Blanc.Uniswap.V4.Proof.SegmentInitialize
import Blanc.Uniswap.V4.Proof.SegmentUnlock
import Blanc.Uniswap.V4.Proof.SegmentSwapAssembly
import Blanc.Uniswap.V4.Proof.ModifyLiquidityJoinRel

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

/-- Selectors already proved, including the read-only group, clear, configuration, pool fee
setters, protocol fee collection, ERC-6909 claim permissions, ERC-6909 claim transfers, sync,
settle, settleFor, take, donate, initialize, ERC-6909 mint and burn, unlock, swap and modifyLiquidity: every selector the runtime accepts. -/
private def selectorClosed (sel : U256) : Bool :=
  decide (GetterSelector sel.toNat) || decide (ClaimPermissionSelector sel.toNat) ||
    sel == Nat.toU256 0x80f0b44c || sel == Nat.toU256 0x2d771389 || sel == Nat.toU256 0xf2fde38b ||
    sel == Nat.toU256 0x095bcdb6 || sel == Nat.toU256 0xfe99049a ||
    sel == Nat.toU256 0x7e87ce7d || sel == Nat.toU256 0x52759651 ||
    sel == Nat.toU256 0x8161b874 || sel == Nat.toU256 0xa5841194 ||
    sel == Nat.toU256 0x11da60b4 || sel == Nat.toU256 0x3dd45adb || sel == Nat.toU256 0x0b0d9c09 ||
    sel == Nat.toU256 0x234266d7 || sel == Nat.toU256 0x6276cbbe ||
    sel == Nat.toU256 0x156e29f6 || sel == Nat.toU256 0xf5298aca || sel == Nat.toU256 0x48c89491 ||
    sel == Nat.toU256 0xf3cd914c || sel == Nat.toU256 0x5a6bcfda

private theorem rules_of_closed {F : Frame.Run.Node} (closed : selectorClosed (managerSelectorWord F.start.context) = true) :
    SessionRulesAt F := by
  simp only [selectorClosed, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at closed
  rcases closed with ((((((((((((((((((((getter | perm) | clear) | controller) | owner) | claimTransfer) |
    claimTransferFrom) | feeProto) | feeLP) | collectFees) | sync) | settle) | settleFor) | take) | donate) | init) | mint) | burn) | unlock) | swap) | modify)
  · rw [managerSelectorWord_toNat] at getter
    exact getterSelector_segmentRules getter
  · rw [managerSelectorWord_toNat] at perm
    exact segmentRulesAt_claimPermission perm
  · exact segmentRulesAt_clear clear
  · exact segmentRulesAt_setProtocolFeeController controller
  · exact segmentRulesAt_transferOwnership owner
  · refine segmentRulesAt_claimTransfer (Or.inl ?_)
    rw [← managerSelectorWord_toNat, claimTransfer, U256.toNat_toU256_of_lt (by decide)]
  · refine segmentRulesAt_claimTransfer (Or.inr ?_)
    rw [← managerSelectorWord_toNat, claimTransferFrom, U256.toNat_toU256_of_lt (by decide)]
  · exact segmentRulesAt_setProtocolFee feeProto
  · exact segmentRulesAt_updateDynamicLPFee feeLP
  · exact segmentRulesAt_collectProtocolFees collectFees
  · exact segmentRulesAt_sync sync
  · exact segmentRulesAt_settlement (Or.inl settle)
  · exact segmentRulesAt_settlement (Or.inr settleFor)
  · exact segmentRulesAt_take take
  · refine segmentRulesAt_donate ?_
    rw [← managerSelectorWord_toNat, donate, U256.toNat_toU256_of_lt (by decide)]
  · exact segmentRulesAt_initialize init
  · refine segmentRulesAt_claimMintBurn (Or.inl ?_)
    rw [← managerSelectorWord_toNat, mint, U256.toNat_toU256_of_lt (by decide)]
  · refine segmentRulesAt_claimMintBurn (Or.inr ?_)
    rw [← managerSelectorWord_toNat, burn, U256.toNat_toU256_of_lt (by decide)]
  · exact segmentRulesAt_unlock unlock
  · exact segmentRulesAt_swap swap
  · exact segmentRulesAt_modifyLiquidity modify

/-- Selectors left to verify in the full segment-accounting theorem. -/
def remainingSegmentSelectors : List U256 := managerSelectors.filter (fun sel => !selectorClosed sel)

/-- Accounting for every remaining accepted selector suffices for every manager frame. -/
theorem segmentRules_of_remaining
    (remaining : ∀ F : Frame.Run.Node, ManagerFrame F → Frame.rawFinished F.exit = true → FrameSized F →
      managerSelectorWord F.start.context ∈ remainingSegmentSelectors → SessionRulesAt F) :
    ∀ F, SessionRulesAt F := by
  intro F S prev n m G frame ok static sized start stop prior keep keepPrice starts recipients code apart fresh parse related
  have covered : SessionRulesAt F := by
    by_cases closed : selectorClosed (managerSelectorWord F.start.context) = true
    · exact rules_of_closed closed
    · apply remaining F frame ok sized
      refine List.mem_filter.mpr ⟨(manager_frame_dispatch frame ok sized).2, ?_⟩
      cases h : selectorClosed (managerSelectorWord F.start.context) with
      | false => rfl
      | true => exact (closed h).elim
  exact covered S prev n m G frame ok static sized start stop prior keep keepPrice starts recipients code apart fresh parse related

/-- Every selector the deployed runtime accepts is closed. -/
theorem remainingSegmentSelectors_eq_nil : remainingSegmentSelectors = [] := by
  decide +kernel

/-- All successful manager segments retain the checked per-account postings. -/
theorem sessionRulesDone : ∀ F, SessionRulesAt F :=
  segmentRules_of_remaining fun _ _ _ _ mem => by
    rw [remainingSegmentSelectors_eq_nil] at mem
    exact absurd mem (List.not_mem_nil)

/-- **Every completed manager frame obeys the segment accounting rule**: the walk side's
hypothesis of the solvency and fee-accrual statements, for the deployed bytecode. -/
theorem segmentRulesDone : SegmentRulesDone :=
  fun F => (sessionRulesDone F).solvency

/-- The deployed manager, from the start of any successful segment up to
its next external call or return. The accounting exposes a single witness
for all listed cells, the exact count and the book inequality together. -/
theorem session_accounting (F : Frame.Run.Node) (S : List Bytes) (prev : Option Frame.Run.Node)
    (n m : Frame.Run.Node) (G : Ghost)
    (frame : ManagerFrame F) (ok : Frame.rawFinished F.exit = true)
    (static : AllStaticProtectedKept F) (sized : FrameSized F)
    (start : SegStartDone F prev n) (stop : SegEndN n m)
    (prior : PriorFrameHashes F n S) (keep : PriorCallsKeepUnlocked F prev n)
    (price : PriorKeepsPrice F n S) (starts : PriorStartsRelated F n)
    (recipients : Blanc.Chain.RecipientOK F.start) (code : ((nodeWorldN n).state.get manager).code.size ≠ 0)
    (apart : PreApart (S ++ segPreN n m ++ constantPres))
    (fresh : FreshZero S (segPreN n m) (nodeWorldN n))
    (parse : ParseZero S (S ++ segPreN n m) (nodeWorldN n))
    (related : RelOn S (nodeWorldN n) G) (count : deltaCount (nodeWorldN n) = nonzeroDeltas S (nodeWorldN n)) :
    ∃ G', RelOn (S ++ segPreN n m) (nodeWorldN m) G' ∧ SessionEffect F S prev n m G G' ∧
      SessionCount (S ++ segPreN n m) (nodeWorldN m) := by
  obtain ⟨G', rel, effect⟩ := sessionRulesDone F S prev n m G frame ok static sized start stop prior keep
    price starts recipients code apart fresh parse related
  have fits := count_fits (S ++ segPreN n m) (nodeWorldN m)
    (preApart_sub apart fun _ hx => List.mem_append_left _ hx)
  refine ⟨G', rel, effect, ?_, fits⟩
  have change := effect.count
  rw [count] at change
  have word : deltaCount (nodeWorldN m) < 2 ^ 256 := tload_lt _ _ _
  omega

end Blanc.V4.Proof
