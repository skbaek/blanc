import Blanc.Chain.WordsHistoryTrace

/-! Actual adjacency in the fee credits, deletion scan, and touched-account sweep. -/

namespace Blanc.Chain

open Jaune

private theorem plainMove {a : Address} {b : Nat} {s t : State} {ds es : List Address}
    (h : StorageUnchanged a s t) :
    OuterWordsMove a (settlementPoint b s ds) (settlementPoint b t es) :=
  ⟨h, .inl rfl⟩

/-- An indexed scan whose markers already record every post-step state, starting after the
first action. Every persistent state change is certified by its corresponding action. -/
theorem outerTrace_scan {α : Type} (a : Address) (code : ByteArray) (b : Nat)
    (s : State) (f : State → α → State) (xs : List α)
    (keeps : ∀ w x, w.getCode a = code → StorageUnchanged a w (f w x)) :
    OuterTrace a code s ((xs.scanl f s).getLast?.getD s)
      ((xs.scanl f s).tail.map (settlementPoint b ·)) where
  pairs i p q hp hq hpk hqr hc hcode _ _ := by
    obtain ⟨w, hw, rfl, _⟩ := scan_tail_map_cut f (settlementPoint b ·) xs s i p hp
    obtain ⟨t, ht, rfl, _⟩ := scan_tail_map_cut f (settlementPoint b ·) xs s (i + 1) q hq
    obtain ⟨x, _, rfl⟩ := scanl_adjacent f xs s hw ht
    exact plainMove (keeps w x hc)
  first p hp := by
    rw [List.head?_eq_getElem?] at hp
    obtain ⟨w, hw, rfl, _⟩ := scan_tail_map_cut f (settlementPoint b ·) xs s 0 p hp
    obtain ⟨x, -, rfl⟩ := scanl_adjacent f xs s List.getElem?_scanl_zero hw
    exact ⟨plain_settlementPoint .., rfl, keeps s x⟩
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

private def txDeleteTrace (b : Nat) (run : Transaction.Result) : List Point :=
  settlementPoint b (txTipState run) (txDeleting run) :: txDeletionPoints b run

private theorem txDeleteTrace_get {b : Nat} {run : Transaction.Result} {i : Nat} {p : Point}
    (h : (txDeleteTrace b run)[i]? = some p) :
    ∃ s, (txDeletionScan run)[i]? = some s ∧ p = settlementPoint b s ((txDeleting run).drop i) := by
  cases i with
  | zero =>
    simp only [txDeleteTrace, List.getElem?_cons_zero, Option.some.injEq] at h
    exact ⟨txTipState run, List.getElem?_scanl_zero, h.symm⟩
  | succ i =>
    simp only [txDeleteTrace, List.getElem?_cons_succ] at h
    exact txDeletionPoints_get h

private theorem txDeleteTrace_length (b : Nat) (run : Transaction.Result) :
    (txDeleteTrace b run).length = (txDeletionScan run).length := by
  simp only [txDeleteTrace, txDeletionPoints, List.length_cons, List.length_map,
    List.length_zipIdx, List.length_tail, txDeletionScan, List.length_scanl,
    Nat.add_sub_cancel]

private theorem txDeleteTrace_valid (a : Address) (code : ByteArray) (b : Nat) (run : Transaction.Result)
    (hn : run.entry.message.context.block.rules.stateGas = none) (hc : code.size ≠ 0) :
    OuterTrace a code (txTipState run) (txDeletedState run) (txDeleteTrace b run) where
  pairs i p q hp hq hpk hr hstart hend _ _ := by
    obtain ⟨w, hw, rfl⟩ := txDeleteTrace_get hp
    obtain ⟨t, ht, rfl⟩ := txDeleteTrace_get hq
    obtain ⟨x, _, rfl⟩ := scanl_adjacent (selfDestructStep run.entry.message.context.block.rules) (txDeleting run)
      (txTipState run) hw ht
    have hcode : ((selfDestructStep run.entry.message.context.block.rules w x).getCode a).size ≠ 0 := by
      change (selfDestructStep run.entry.message.context.block.rules w x).getCode a = code at hend
      rw [hend]
      exact hc
    exact plainMove (selfDestructStep_storageUnchanged_of_code hn hcode)
  first p hp := by
    simp only [txDeleteTrace, List.head?_cons, Option.some.injEq] at hp
    subst p
    exact ⟨plain_settlementPoint .., rfl, fun _ => .refl _ _⟩
  last p hp := by
    rw [List.getLast?_eq_getElem?] at hp
    obtain ⟨w, hw, rfl⟩ := txDeleteTrace_get hp
    rw [txDeleteTrace_length, ← List.getLast?_eq_getElem?] at hw
    exact ⟨plain_settlementPoint .., by unfold txDeletedState; rw [hw]; rfl⟩
  empty h := by cases h

/-- The actual settlement points after the top-level message are a single trace from its output
state to the accepted transaction state. The first point clears the whole transient store. -/
theorem txSettlement_outerTrace {block : BlockContext} {s : State} {outcome : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {bout : BlockOutput}
    (a : Address) (code : ByteArray) (b : Nat) (hc : code.size ≠ 0)
    (hn : run.entry.message.context.block.rules.stateGas = none)
    (h : Transaction.run block s outcome tx index = .ok (run, bout)) :
    OuterTrace a code (run.messageResult.settlement run.entry).state run.state (txSettlementPoints b run) := by
  have hcredit1 (hcode : (run.messageResult.settlement run.entry).state.getCode a = code) :
      StorageUnchanged a (run.messageResult.settlement run.entry).state (txRefundState run) :=
    addBalance_storageUnchanged a (Or.inr (by change ((run.messageResult.settlement run.entry).state.getCode a).size ≠ 0; rwa [hcode])) _ _
  have hcredit2 (hcode : (txRefundState run).getCode a = code) :
      StorageUnchanged a (txRefundState run) (txTipState run) :=
    addBalance_storageUnchanged a (Or.inr (by change ((txRefundState run).getCode a).size ≠ 0; rwa [hcode])) _ _
  have h1 := OuterTrace.marker (code := code) (pt := settlementPoint b (txRefundState run) (txDeleting run))
    (plain_settlementPoint ..) rfl rfl hcredit1
  -- Include the tip credit as the first state of the deletion scan.
  have hdel := txDeleteTrace_valid a code b run hn hc
  have hdel' : OuterTrace a code (txRefundState run) (txDeletedState run) (txDeleteTrace b run) :=
    ⟨hdel.pairs, (fun pt hpt => by
      simp only [txDeleteTrace, List.head?_cons, Option.some.injEq] at hpt
      subst pt
      exact ⟨plain_settlementPoint .., rfl, hcredit2⟩), hdel.last, fun h => by cases h⟩
  have hsweep := outerTrace_scan a code b (txDeletedState run)
    (sweepStep run.entry.message.context.block.rules) (txSwept run)
    (fun w x hcode => sweepStep_storageUnchanged (by rwa [hcode]) x)
  rw [txState_eq_sweep h]
  exact h1.append (hdel'.append hsweep)

end Blanc.Chain
