import Blanc.Chain.CodeHistoryStateCut
import Blanc.Uniswap.V4.Proof.OwedCodeRootCut

/-! Manager code at any cut in the fee, deletion, and empty-account sweep points. -/

namespace Blanc.V4.Proof.Owed

open Jaune Blanc.Chain

private theorem scan_points_manager_code {α : Type} {f : State → α → State}
    {xs : List α} {s : State} (b : Nat)
    (h : ∀ st ∈ xs.scanl f s, st.getCode manager = managerCode) :
    ManagerCodePoints ((xs.scanl f s).map (settlementPoint b ·)) := by
  intro pt hp
  obtain ⟨st, hs, rfl⟩ := List.mem_map.mp hp
  exact pointManagerCode_of_noVisit rfl (h st hs)

private theorem sweep_points_manager_from_start {run : TransactionRun} (b : Nat)
    (hc : (txDeletedState run).getCode manager = managerCode) :
    ManagerCodePoints (txSweepPoints b run) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode manager = managerCode := by
  have hs := code_scan (xs := txSwept run) (f := sweepStep run.entry.message.context.block.rules) hc
    (fun st a ht => sweepStep_keep_code managerCode_size_ne ht a)
  refine ⟨?_, code_last hc hs⟩
  intro pt hp
  obtain ⟨st, hm, rfl⟩ := List.mem_map.mp hp
  exact pointManagerCode_of_noVisit rfl (hs st (List.mem_of_mem_tail hm))

private theorem sweep_points_manager_from_cut {run : TransactionRun} (b : Nat)
    {i : Nat} {pt : Point} (hi : (txSweepPoints b run)[i]? = some pt)
    (hc : pt.world.state.getCode manager = managerCode) :
    ManagerCodePoints ((txSweepPoints b run).drop i) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode manager = managerCode := by
  unfold txSweepPoints txSweepScan at hi
  obtain ⟨st, hs, rfl, hdrop⟩ := scan_tail_map_cut (s := txDeletedState run)
    (sweepStep run.entry.message.context.block.rules) (settlementPoint b ·) (txSwept run) _ _ hi
  have hcodes := code_scan (xs := (txSwept run).drop (i + 1))
    (f := sweepStep run.entry.message.context.block.rules) hc
    (fun st a ht => sweepStep_keep_code managerCode_size_ne ht a)
  refine ⟨?_, ?_⟩
  · unfold txSweepPoints txSweepScan
    rw [hdrop]
    exact scan_points_manager_code b hcodes
  · unfold txSweepScan
    rw [scanl_final_after_cut _ _ _ _ _ hs]
    exact code_last hc hcodes

private theorem delete_points_manager_from_tip {run : TransactionRun} (b : Nat)
    (hc : (txTipState run).getCode manager = managerCode) (hd : manager ∉ txDeleting run) :
    ManagerCodePoints (txDeletionPoints b run ++ txSweepPoints b run) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode manager = managerCode := by
  have hcodes : ∀ st ∈ txDeletionScan run, st.getCode manager = managerCode :=
    fun st hs => (selfDestructScan_keep_code hd st hs).trans hc
  obtain ⟨hsw, hf⟩ := sweep_points_manager_from_start b (code_last hc hcodes)
  refine ⟨managerCodePoints_append ?_ hsw, hf⟩
  intro pt hpt
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hpt
  obtain ⟨st, hs, rfl⟩ := txDeletionPoints_get hi
  exact pointManagerCode_of_noVisit rfl (hcodes st (List.mem_of_getElem? hs))

private theorem delete_points_manager_from_cut {run : TransactionRun} (b : Nat)
    {i : Nat} {pt : Point} (hi : (txDeletionPoints b run)[i]? = some pt)
    (hc : pt.world.state.getCode manager = managerCode) (hd : manager ∉ pt.deleting) :
    ManagerCodePoints ((txDeletionPoints b run).drop i ++ txSweepPoints b run) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode manager = managerCode := by
  obtain ⟨st, hs, rfl⟩ := txDeletionPoints_get hi
  let f := selfDestructStep run.entry.message.context.block.rules
  have hcodes : ∀ s ∈ ((txDeleting run).drop (i + 1)).scanl f st, s.getCode manager = managerCode :=
    fun s h => (selfDestructScan_keep_code hd s h).trans hc
  have hlast : (txDeletedState run).getCode manager = managerCode := by
    unfold txDeletedState txDeletionScan
    rw [scanl_final_after_cut _ _ _ _ _ hs]
    exact code_last hc hcodes
  obtain ⟨hsw, hf⟩ := sweep_points_manager_from_start b hlast
  refine ⟨managerCodePoints_append ?_ hsw, hf⟩
  intro pt hp
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hp
  rw [List.getElem?_drop] at hj
  obtain ⟨s, hk, rfl⟩ := txDeletionPoints_get hj
  apply pointManagerCode_of_noVisit rfl
  apply hcodes s
  apply List.mem_of_getElem?
  rw [← scanl_drop_state f (txDeleting run) (txTipState run) (i + 1) st hs, List.getElem?_drop]
  rwa [show i + 1 + j = i + j + 1 by omega]

private theorem txManagerFromTip {run : TransactionRun} (b : Nat)
    (hc : (txTipState run).getCode manager = managerCode) (hd : manager ∉ txDeleting run) :
    ManagerCodePoints (settlementPoint b (txTipState run) (txDeleting run) ::
      (txDeletionPoints b run ++ txSweepPoints b run)) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode manager = managerCode := by
  obtain ⟨hpts, hf⟩ := delete_points_manager_from_tip b hc hd
  exact ⟨managerCodePoints_cons (pointManagerCode_of_noVisit rfl hc) hpts, hf⟩

private theorem txManagerFromRefund {run : TransactionRun} (b : Nat)
    (hc : (txRefundState run).getCode manager = managerCode) (hd : manager ∉ txDeleting run) :
    ManagerCodePoints (txSettlementPoints b run) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode manager = managerCode := by
  obtain ⟨h, hf⟩ := txManagerFromTip b (code_addBalance managerCode_size_ne hc _ _) hd
  exact ⟨managerCodePoints_cons (pointManagerCode_of_noVisit rfl hc) h, hf⟩

/-- After the message settlement, the actual fee, deletion and sweep points preserve the code. -/
theorem tx_settlement_manager_from_message {run : TransactionRun} (b : Nat)
    (hc : (run.message.settlement run.entry).state.getCode manager = managerCode)
    (hd : manager ∉ (run.message.settlement run.entry).accountsToDelete) :
    ManagerCodePoints (txSettlementPoints b run) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode manager = managerCode :=
  txManagerFromRefund b (code_addBalance managerCode_size_ne hc _ _)
    (fun h => hd (Std.HashSet.mem_toList.mp h))

/-- A quiet cut at a fee credit or scan point propagates to all later settlement points, even
if earlier deletion steps preceded the root. -/
theorem tx_settlement_manager_quiet_suffix {run : TransactionRun} (b : Nat)
    {i : Nat} {pt : Point} (hi : (txSettlementPoints b run)[i]? = some pt)
    (hc : pt.world.state.getCode manager = managerCode) (hq : Quiet manager pt) :
    ManagerCodePoints ((txSettlementPoints b run).drop i) ∧
      ((txSweepScan run).getLast?.getD (txDeletedState run)).getCode manager = managerCode := by
  cases i with
  | zero =>
    simp only [txSettlementPoints, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at hi
    subst pt
    exact txManagerFromRefund b hc hq.2.2
  | succ i =>
    cases i with
    | zero =>
      simp only [txSettlementPoints, List.cons_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hi
      subst pt
      exact txManagerFromTip b hc hq.2.2
    | succ i =>
      simp only [txSettlementPoints, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.drop_succ_cons] at hi ⊢
      rcases drop_at_append hi with ⟨hpt, hdrop⟩ | ⟨hpt, hdrop⟩
      · rw [hdrop]
        exact delete_points_manager_from_cut b hpt hc hq.2.2
      · rw [hdrop]
        exact sweep_points_manager_from_cut b hpt hc

end Blanc.V4.Proof.Owed
