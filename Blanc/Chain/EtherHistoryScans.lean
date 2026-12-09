import Blanc.Chain.EtherHistoryTrace

/-! Ether accounting at fee credits, deletions, sweeps and validator withdrawals. -/

namespace Blanc.Chain

open Jaune

private theorem etherTrace_scan {α : Type} (a : Address) (code : ByteArray) (cut b : Nat)
    (s : State) (f : State → α → State) (xs : List α)
    (mono : ∀ (i : Nat) w x, (xs.scanl f s)[i]? = some w → xs[i]? = some x → cut ≤ b →
      bal w a ≤ bal (f w x) a) :
    EtherOuterTrace a code cut s ((xs.scanl f s).getLast?.getD s)
      ((xs.scanl f s).tail.map (settlementPoint b ·)) where
  pairs i p q hp hq _ _ _ _ _ _ _ _ hb := by
    obtain ⟨w, hw, rfl, _⟩ := scan_tail_map_cut f (settlementPoint b ·) xs s i p hp
    obtain ⟨t, ht, rfl, _⟩ := scan_tail_map_cut f (settlementPoint b ·) xs s (i + 1) q hq
    obtain ⟨x, hx, rfl⟩ := scanl_adjacent f xs s hw ht
    exact EtherMove.of_marker rfl (mono _ _ _ hw hx hb)
  first p hp := by
    rw [List.head?_eq_getElem?] at hp
    obtain ⟨w, hw, rfl, _⟩ := scan_tail_map_cut f (settlementPoint b ·) xs s 0 p hp
    obtain ⟨x, hx, rfl⟩ := scanl_adjacent f xs s List.getElem?_scanl_zero hw
    exact ⟨plain_settlementPoint .., fun _ hb => mono _ _ _ List.getElem?_scanl_zero hx hb⟩
  last p hp := by
    rw [List.getLast?_map, List.getLast?_tail, List.length_scanl] at hp
    split at hp
    · cases hp
    · cases h : (xs.scanl f s).getLast? with
      | none => rw [h] at hp; cases hp
      | some t =>
        rw [h] at hp
        simp only [Option.map_some, Option.some.injEq] at hp
        subst p
        exact ⟨plain_settlementPoint .., rfl⟩
  empty h := by
    have hlen := congrArg List.length h
    simp only [List.length_map, List.length_tail, List.length_scanl, Nat.add_sub_cancel, List.length_nil] at hlen
    rw [List.length_eq_zero_iff.mp hlen]
    rfl

private theorem withdrawal_scan_bound (ws : List Withdrawal) (s : State)
    {i : Nat} {w : State} {wd : Withdrawal}
    (hw : (ws.scanl withdrawalStep s)[i]? = some w) (hwd : ws[i]? = some wd)
    (hb : totalEther s + withdrawalTotal ws < 2 ^ 256) :
    totalEther w + wd.amount.toNat * 10 ^ 9 < 2 ^ 256 := by
  induction ws generalizing s i with
  | nil => cases hwd
  | cons x xs ih =>
    have hcons : withdrawalTotal (x :: xs) = x.amount.toNat * 10 ^ 9 + withdrawalTotal xs := rfl
    rw [hcons] at hb
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, List.getElem?_scanl_zero] at hw hwd
      subst w wd
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) hb
    | succ i =>
      simp only [List.scanl_cons, List.getElem?_cons_succ] at hw hwd
      have hb0 : totalEther s + withdrawalTotal [x] < 2 ^ 256 := by
        change totalEther s + (x.amount.toNat * 10 ^ 9 + 0) < 2 ^ 256
        rw [Nat.add_zero]
        exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right _ _) _) hb
      have hx : totalEther (withdrawalStep s x) = totalEther s + x.amount.toNat * 10 ^ 9 := by
        have h := (withdrawals_exact [x] s hb0).1
        change totalEther (withdrawalStep s x) = totalEther s + (x.amount.toNat * 10 ^ 9 + 0) at h
        rwa [Nat.add_zero] at h
      have htail : totalEther (withdrawalStep s x) + withdrawalTotal xs < 2 ^ 256 := by
        rw [hx, Nat.add_assoc]
        exact hb
      exact ih (withdrawalStep s x) (i := i) hw hwd htail

/-- Every recorded withdrawal uses the remaining budget of the actual withdrawal list. -/
theorem withdrawals_etherTrace (a : Address) (code : ByteArray) (cut b : Nat)
    (s : State) (ws : List Withdrawal) (h : cut ≤ b → totalEther s + withdrawalTotal ws < 2 ^ 256) :
    EtherOuterTrace a code cut s (processWithdrawalsState s ws)
      ((ws.scanl withdrawalStep s).tail.map (settlementPoint b ·)) := by
  have hs := etherTrace_scan a code cut b s withdrawalStep ws (fun _ w wd hw hwd hb =>
    withdrawalStep_balance_mono w wd a (withdrawal_scan_bound ws s hw hwd (h hb)))
  rw [scanl_getLast] at hs
  exact hs

private theorem txTipDelete_get {b : Nat} {run : Transaction.Result} {i : Nat} {p : Point}
    (h : (settlementPoint b (txTipState run) (txDeleting run) :: txDeletionPoints b run)[i]? = some p) :
    ∃ s, (txDeletionScan run)[i]? = some s ∧ p = settlementPoint b s ((txDeleting run).drop i) := by
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨txTipState run, List.getElem?_scanl_zero, h.symm⟩
  | succ i =>
    simp only [List.getElem?_cons_succ] at h
    exact txDeletionPoints_get h

private theorem txTipDelete_etherTrace (a : Address) (code : ByteArray) (cut b : Nat)
    (run : Transaction.Result) (hs : code.size ≠ 0)
    (hn : run.entry.message.context.block.rules.stateGas = none)
    (hbound : cut ≤ b → TxBound B run) :
    EtherOuterTrace a code cut (txRefundState run) (txDeletedState run)
      (settlementPoint b (txTipState run) (txDeleting run) :: txDeletionPoints b run) where
  pairs i p q hp hq _ _ _ hend _ _ _ _ _ := by
    obtain ⟨w, hw, rfl⟩ := txTipDelete_get hp
    obtain ⟨t, ht, rfl⟩ := txTipDelete_get hq
    obtain ⟨x, _, rfl⟩ := scanl_adjacent (selfDestructStep run.entry.message.context.block.rules)
      (txDeleting run) (txTipState run) hw ht
    have hcode : ((selfDestructStep run.entry.message.context.block.rules w x).getCode a).size ≠ 0 := by
      change (selfDestructStep run.entry.message.context.block.rules w x).getCode a = code at hend
      rwa [hend]
    exact EtherMove.of_marker rfl (selfDestructStep_balance_of_code hn hcode).ge
  first p hp := by
    cases hp
    exact ⟨plain_settlementPoint .., fun _ hb => (hbound hb).tip_balance_mono a⟩
  last p hp := by
    rw [List.getLast?_eq_getElem?] at hp
    obtain ⟨w, hw, rfl⟩ := txTipDelete_get hp
    have hlen : (settlementPoint b (txTipState run) (txDeleting run) :: txDeletionPoints b run).length =
        (txDeletionScan run).length := by
      simp only [txDeletionPoints, List.length_cons, List.length_map, List.length_zipIdx,
        List.length_tail, txDeletionScan, List.length_scanl, Nat.add_sub_cancel]
    rw [hlen, ← List.getLast?_eq_getElem?] at hw
    exact ⟨plain_settlementPoint .., by unfold txDeletedState; rw [hw]; rfl⟩
  empty h := by cases h

/-- The actual message settlement, refund, tip, deletion and sweep points of a transaction. -/
theorem txSettlement_etherTrace {block : BlockContext} {s : State} {outcome : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {bout : BlockOutput}
    (a : Address) (code : ByteArray) (cut b : Nat) (hc : code.size ≠ 0)
    (hn : block.rules.stateGas = none)
    (h : Transaction.run block s outcome tx index = .ok (run, bout))
    (hb : cut ≤ b → totalEther s < 2 ^ 256) :
    EtherOuterTrace a code cut (run.messageResult.settlement run.entry).state run.state (txSettlementPoints b run) := by
  obtain ⟨_, _, hp, he, _⟩ := transaction_run_input h
  obtain ⟨_, hcontext, _, _⟩ := transaction_prepare_start hp
  rw [← he] at hcontext
  have hnr : run.entry.message.context.block.rules.stateGas = none := by rwa [hcontext]
  have hbound hcut := transaction_bound hn (hb hcut) h
  have hr := EtherOuterTrace.marker (code := code)
    (p := settlementPoint b (txRefundState run) (txDeleting run))
    (plain_settlementPoint ..) rfl (fun _ hcut => (hbound hcut).refund_balance_mono a)
  have hd := txTipDelete_etherTrace a code cut b run hc hnr hbound
  have hs := etherTrace_scan a code cut b (txDeletedState run)
    (sweepStep run.entry.message.context.block.rules) (txSwept run)
    (fun _ w x _ _ _ => (sweepStep_balance w a x).ge)
  rw [txState_eq_sweep h]
  exact hr.append (hd.append hs)

end Blanc.Chain
