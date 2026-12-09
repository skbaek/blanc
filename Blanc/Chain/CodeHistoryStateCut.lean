import Blanc.Chain.CodeHistoryBody
import Blanc.Chain.CodeHistoryEventOrder

/-! Account-state cuts in balance-credit, account-deletion, and empty-account-sweep scans. -/

namespace Blanc.Chain

open Jaune

/-- The state observed at index `i` of a left scan is the start of the remaining scan. -/
theorem scanl_drop_state {α β : Type} (f : β → α → β) (xs : List α)
    (s : β) (i : Nat) (st : β) (h : (xs.scanl f s)[i]? = some st) :
    (xs.scanl f s).drop i = (xs.drop i).scanl f st := by
  induction xs generalizing i s with
  | nil =>
    cases i with
    | zero =>
      simp only [List.scanl_nil, List.getElem?_cons_zero, Option.some.injEq] at h
      subst st
      rfl
    | succ i => simp only [List.scanl_nil, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.scanl_cons, List.getElem?_cons_zero, Option.some.injEq] at h
      subst st
      rfl
    | succ i =>
      simp only [List.scanl_cons, List.getElem?_cons_succ] at h
      simp only [List.scanl_cons, List.drop_succ_cons]
      exact ih _ _ h

/-- The last scan state can be read after cutting at any observed state. -/
theorem scanl_final_after_cut {α β : Type} (f : β → α → β) (xs : List α)
    (s : β) (i : Nat) (st : β) (h : (xs.scanl f s)[i]? = some st) :
    (xs.scanl f s).getLast?.getD s = ((xs.drop i).scanl f st).getLast?.getD st := by
  induction xs generalizing i s with
  | nil =>
    cases i with
    | zero =>
      simp only [List.scanl_nil, List.getElem?_cons_zero, Option.some.injEq] at h
      subst st
      rfl
    | succ i => simp only [List.scanl_nil, List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq] at h
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.scanl_cons, List.getElem?_cons_zero, Option.some.injEq] at h
      subst st
      rfl
    | succ i =>
      simp only [List.scanl_cons, List.getElem?_cons_succ] at h
      rw [scanl_getLast, List.foldl_cons, ← scanl_getLast]
      exact ih _ _ h

/-- Cut a mapped scan whose entries do not carry per-index metadata. -/
theorem scan_tail_map_cut {α β γ : Type} (f : β → α → β) (mark : β → γ) (xs : List α)
    (s : β) (i : Nat) (pt : γ) (h : ((xs.scanl f s).tail.map mark)[i]? = some pt) :
    ∃ st, (xs.scanl f s)[i + 1]? = some st ∧ mark st = pt ∧
      ((xs.scanl f s).tail.map mark).drop i = ((xs.drop (i + 1)).scanl f st).map mark := by
  rw [List.getElem?_map] at h
  cases hk : (xs.scanl f s).tail[i]? with
  | none => rw [hk] at h; cases h
  | some st =>
    rw [hk] at h
    have hs : (xs.scanl f s)[i + 1]? = some st := by
      rwa [List.getElem?_tail] at hk
    refine ⟨st, hs, Option.some.inj h, ?_⟩
    rw [← List.map_drop, List.drop_tail, scanl_drop_state f xs s (i + 1) st hs]

/-- The two fee credits and the deletion and sweep scans that follow the message trace. -/
def txRefundState (run : Transaction.Result) : State :=
  (run.messageResult.settlement run.entry).state.addBalance run.sender
    (run.gasSettlement.gasLeft * run.effectiveGasPrice).toU256

def txTipState (run : Transaction.Result) : State :=
  let b := run.entry.message.context.block
  (txRefundState run).addBalance b.coinbase
    (run.gasSettlement.gasUsed * (run.effectiveGasPrice - b.baseFeePerGas)).toU256

def txDeleting (run : Transaction.Result) : List Address :=
  (run.messageResult.settlement run.entry).accountsToDelete.toList

def txDeletionScan (run : Transaction.Result) : List State :=
  (txDeleting run).scanl (selfDestructStep run.entry.message.context.block.rules) (txTipState run)

def txDeletedState (run : Transaction.Result) : State :=
  (txDeletionScan run).getLast?.getD (txTipState run)

def txSwept (run : Transaction.Result) : List Address :=
  (run.messageResult.settlement run.entry).touchedAccounts.toList

def txSweepScan (run : Transaction.Result) : List State :=
  (txSwept run).scanl (sweepStep run.entry.message.context.block.rules) (txDeletedState run)

def settlementPoint (b : Nat) (s : State) (pending : List Address := []) : Point :=
  { world := stateWorld s, block := b, deleting := pending }

def txDeletionPoints (b : Nat) (run : Transaction.Result) : List Point :=
  (txDeletionScan run).tail.zipIdx.map (fun (s, i) => settlementPoint b s ((txDeleting run).drop (i + 1)))

def txSweepPoints (b : Nat) (run : Transaction.Result) : List Point :=
  (txSweepScan run).tail.map (settlementPoint b ·)

def txSettlementPoints (b : Nat) (run : Transaction.Result) : List Point :=
  [settlementPoint b (txRefundState run) (txDeleting run),
    settlementPoint b (txTipState run) (txDeleting run)] ++ txDeletionPoints b run ++ txSweepPoints b run

theorem txPoints_eq_settlement (b : Nat) (run : Transaction.Result) :
    txPoints b run =
      {world := stateWorld run.entry.message.context.tx.originalState, block := b} ::
      {world := run.entry.checkpoint.world, block := b} ::
      (topPoints b run.messageResult ++ txSettlementPoints b run) := by
  unfold txPoints txSettlementPoints txDeletionPoints txSweepPoints txDeletionScan txSweepScan
    txDeleting txSwept txDeletedState txTipState txRefundState settlementPoint
  dsimp only
  rw [List.append_assoc, List.append_assoc]
  rfl

/-- Read a deletion marker at its exact state-scan index. Its pending set is the unconsumed input. -/
theorem txDeletionPoints_get {b : Nat} {run : Transaction.Result} {i : Nat} {pt : Point}
    (h : (txDeletionPoints b run)[i]? = some pt) :
    ∃ st, (txDeletionScan run)[i + 1]? = some st ∧
      pt = settlementPoint b st ((txDeleting run).drop (i + 1)) := by
  unfold txDeletionPoints at h
  rw [List.getElem?_map, List.getElem?_zipIdx] at h
  cases hs : (txDeletionScan run).tail[i]? with
  | none => rw [hs] at h; cases h
  | some st =>
    rw [hs] at h
    rw [List.getElem?_tail] at hs
    exact ⟨st, hs, by simpa only [Option.map_some, Nat.zero_add] using (Option.some.inj h).symm⟩

/-- A transaction's operation record describes its final state after the deletion and sweep scans. -/
theorem txState_eq_sweep {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {bo : BlockOutput}
    (h : Transaction.run block q bout tx index = .ok (run, bo)) :
    run.state = (txSweepScan run).getLast?.getD (txDeletedState run) :=
  (txSettledState_of_run h).symm

end Blanc.Chain
