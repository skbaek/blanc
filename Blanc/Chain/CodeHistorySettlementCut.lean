import Blanc.Chain.CodeHistoryStateCut
import Blanc.Chain.CodeHistoryRootCut

/-! Steady code at any cut in the fee, deletion, and empty-account sweep points. -/

namespace Blanc.Chain

open Jaune Blanc.Lift

variable {a : Address} {code : ByteArray}

variable [SteadyCode code]

omit [SteadyCode code] in
private theorem scan_points_code {α : Type} {f : State → α → State}
    {xs : List α} {s : State} (b : Nat)
    (h : ∀ st ∈ xs.scanl f s, st.getCode a = code) :
    CodePoints a code ((xs.scanl f s).map (settlementPoint b ·)) := by
  intro pt hp
  obtain ⟨st, hs, rfl⟩ := List.mem_map.mp hp
  exact pointCode_of_noVisit rfl (h st hs)

private theorem sweep_points_code_from_start {run : Transaction.Result} (b : Nat)
    (hc : (txDeletedState run).getCode a = code) :
    CodePoints a code (txSweepPoints b run) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode a = code := by
  have hs := code_scan (xs := txSwept run) (f := sweepStep run.entry.message.context.block.rules) hc
    (fun st a ht => sweepStep_keep_code SteadyCode.size_ne ht a)
  refine ⟨?_, code_last hc hs⟩
  intro pt hp
  obtain ⟨st, hm, rfl⟩ := List.mem_map.mp hp
  exact pointCode_of_noVisit rfl (hs st (List.mem_of_mem_tail hm))

private theorem sweep_points_code_from_cut {run : Transaction.Result} (b : Nat)
    {i : Nat} {pt : Point} (hi : (txSweepPoints b run)[i]? = some pt)
    (hc : pt.world.state.getCode a = code) :
    CodePoints a code ((txSweepPoints b run).drop i) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode a = code := by
  unfold txSweepPoints txSweepScan at hi
  obtain ⟨st, hs, rfl, hdrop⟩ := scan_tail_map_cut (s := txDeletedState run)
    (sweepStep run.entry.message.context.block.rules) (settlementPoint b ·) (txSwept run) _ _ hi
  have hcodes := code_scan (xs := (txSwept run).drop (i + 1))
    (f := sweepStep run.entry.message.context.block.rules) hc
    (fun st a ht => sweepStep_keep_code SteadyCode.size_ne ht a)
  refine ⟨?_, ?_⟩
  · unfold txSweepPoints txSweepScan
    rw [hdrop]
    exact scan_points_code b hcodes
  · unfold txSweepScan
    rw [scanl_final_after_cut _ _ _ _ _ hs]
    exact code_last hc hcodes

private theorem delete_points_code_from_tip {run : Transaction.Result} (b : Nat)
    (hc : (txTipState run).getCode a = code) (hd : a ∉ txDeleting run) :
    CodePoints a code (txDeletionPoints b run ++ txSweepPoints b run) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode a = code := by
  have hcodes : ∀ st ∈ txDeletionScan run, st.getCode a = code :=
    fun st hs => (selfDestructScan_keep_code hd st hs).trans hc
  obtain ⟨hsw, hf⟩ := sweep_points_code_from_start b (code_last hc hcodes)
  refine ⟨codePoints_append ?_ hsw, hf⟩
  intro pt hpt
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpt
  obtain ⟨st, hs, rfl⟩ := txDeletionPoints_get hi
  exact pointCode_of_noVisit rfl (hcodes st (List.mem_of_getElem? hs))

private theorem delete_points_code_from_cut {run : Transaction.Result} (b : Nat)
    {i : Nat} {pt : Point} (hi : (txDeletionPoints b run)[i]? = some pt)
    (hc : pt.world.state.getCode a = code) (hd : a ∉ pt.deleting) :
    CodePoints a code ((txDeletionPoints b run).drop i ++ txSweepPoints b run) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode a = code := by
  obtain ⟨st, hs, rfl⟩ := txDeletionPoints_get hi
  let f := selfDestructStep run.entry.message.context.block.rules
  have hcodes : ∀ s ∈ ((txDeleting run).drop (i + 1)).scanl f st, s.getCode a = code :=
    fun s h => (selfDestructScan_keep_code hd s h).trans hc
  have hlast : (txDeletedState run).getCode a = code := by
    unfold txDeletedState txDeletionScan
    rw [scanl_final_after_cut _ _ _ _ _ hs]
    exact code_last hc hcodes
  obtain ⟨hsw, hf⟩ := sweep_points_code_from_start b hlast
  refine ⟨codePoints_append ?_ hsw, hf⟩
  intro pt hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  rw [List.getElem?_drop] at hj
  obtain ⟨s, hk, rfl⟩ := txDeletionPoints_get hj
  apply pointCode_of_noVisit rfl
  apply hcodes s
  apply List.mem_of_getElem?
  rw [← scanl_drop_state f (txDeleting run) (txTipState run) (i + 1) st hs, List.getElem?_drop]
  rwa [show i + 1 + j = i + j + 1 by omega]

private theorem txCodeFromTip {run : Transaction.Result} (b : Nat)
    (hc : (txTipState run).getCode a = code) (hd : a ∉ txDeleting run) :
    CodePoints a code (settlementPoint b (txTipState run) (txDeleting run) ::
      (txDeletionPoints b run ++ txSweepPoints b run)) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode a = code := by
  obtain ⟨hpts, hf⟩ := delete_points_code_from_tip b hc hd
  exact ⟨codePoints_cons (pointCode_of_noVisit rfl hc) hpts, hf⟩

private theorem txCodeFromRefund {run : Transaction.Result} (b : Nat)
    (hc : (txRefundState run).getCode a = code) (hd : a ∉ txDeleting run) :
    CodePoints a code (txSettlementPoints b run) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode a = code := by
  obtain ⟨h, hf⟩ := txCodeFromTip b (code_addBalance SteadyCode.size_ne hc _ _) hd
  exact ⟨codePoints_cons (pointCode_of_noVisit rfl hc) h, hf⟩

/-- After the message settlement, the actual fee, deletion and sweep points preserve the code. -/
theorem tx_settlement_code_from_message {run : Transaction.Result} (b : Nat)
    (hc : (run.messageResult.settlement run.entry).state.getCode a = code)
    (hd : a ∉ (run.messageResult.settlement run.entry).accountsToDelete) :
    CodePoints a code (txSettlementPoints b run) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode a = code :=
  txCodeFromRefund b (code_addBalance SteadyCode.size_ne hc _ _)
    (fun h => hd (Std.HashSet.mem_toList.mp h))

/-- A quiet cut at a fee credit or scan point propagates to all later settlement points, even
if earlier deletion steps preceded the root. -/
theorem tx_settlement_code_quiet_suffix {run : Transaction.Result} (b : Nat)
    {i : Nat} {pt : Point} (hi : (txSettlementPoints b run)[i]? = some pt)
    (hc : pt.world.state.getCode a = code) (hq : Quiet a pt) :
    CodePoints a code ((txSettlementPoints b run).drop i) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode a = code := by
  cases i with
  | zero =>
    simp only [txSettlementPoints, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst pt
    exact txCodeFromRefund b hc hq.2.2
  | succ i =>
    cases i with
    | zero =>
      simp only [txSettlementPoints, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hi
      subst pt
      exact txCodeFromTip b hc hq.2.2
    | succ i =>
      simp only [txSettlementPoints, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.drop_succ_cons] at hi ⊢
      rcases drop_at_append hi with ⟨hpt, hdrop⟩ | ⟨hpt, hdrop⟩
      · rw [hdrop]
        exact delete_points_code_from_cut b hpt hc hq.2.2
      · rw [hdrop]
        exact sweep_points_code_from_cut b hpt hc

end Blanc.Chain
