import Blanc.Chain.CodeHistoryEffects
import Blanc.Chain.RunFacts

/-! The operation prefix after native settlement, balance credits, and account sweeps. -/

namespace Blanc.Chain

open Jaune

theorem code_addBalance {a : Address} {s : State} {code : ByteArray}
    (hsize : code.size ≠ 0) (hc : s.getCode a = code) (b : Address) (v : U256) :
    (s.addBalance b v).getCode a = code := by
  have hn : (s.get a).code.size ≠ 0 := by
    change (s.getCode a).size ≠ 0
    rwa [hc]
  exact (State.setBalance_get_protected (Or.inr hn) b _).2.1.trans hc

theorem sweepStep_keep_code {rules : ForkRules} {s : State} {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hc : s.getCode a = code) (b : Address) :
    (sweepStep rules s b).getCode a = code := by
  unfold sweepStep
  split
  · split
    · rename_i hempty
      have hne : b ≠ a := by
        intro hab
        subst b
        exact hsize (hc ▸ hempty.2.1)
      unfold destroyAccount State.getCode State.get
      rw [Std.TreeMap.getD_erase, ite_eq_right (fun he => hne (compare_eq_iff_eq.mp he))]
      exact hc
    · exact hc
  · exact hc

theorem code_scan {α : Type} {a : Address} {s : State} {code : ByteArray}
    {f : State → α → State} {xs : List α} (hc : s.getCode a = code)
    (keep : ∀ st x, st.getCode a = code → (f st x).getCode a = code) :
    ∀ t ∈ xs.scanl f s, t.getCode a = code := by
  induction xs generalizing s with
  | nil =>
    intro t ht
    simp only [List.scanl_nil, List.mem_singleton] at ht
    exact ht ▸ hc
  | cons x xs ih =>
    intro t ht
    rw [List.scanl_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact hc
    · exact ih (keep _ _ hc) _ ht

theorem code_last {α : Type} {a : Address} {s : State} {code : ByteArray}
    {f : State → α → State} {xs : List α}
    (hc : s.getCode a = code) (keep : ∀ st ∈ xs.scanl f s, st.getCode a = code) :
    ((xs.scanl f s).getLast?.getD s).getCode a = code := by
  cases h : (xs.scanl f s).getLast? with
  | none => exact hc
  | some t => exact keep t (List.mem_of_getLast? h)

/-- The account survives the actual settlement's two fee credits, deletion scan, and touched
account sweep. -/
theorem txSettledState_keep_code {run : Transaction.Result} {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hc : (run.messageResult.settlement run.entry).state.getCode a = code)
    (hd : a ∉ (run.messageResult.settlement run.entry).accountsToDelete) :
    (txSettledState run).getCode a = code := by
  let block := run.entry.message.context.block
  let effects := run.messageResult.settlement run.entry
  let credited := (effects.state.addBalance run.sender
    (run.gasSettlement.gasLeft * run.effectiveGasPrice).toU256).addBalance block.coinbase
    (run.gasSettlement.gasUsed * (run.effectiveGasPrice - block.baseFeePerGas)).toU256
  let deleted := (effects.accountsToDelete.toList.scanl (selfDestructStep block.rules) credited).getLast?.getD credited
  have hcredit : credited.getCode a = code :=
    code_addBalance hsize (code_addBalance hsize hc _ _) _ _
  have hdeleted : deleted.getCode a = code :=
    code_last hcredit (fun s hs =>
      (selfDestructScan_keep_code (fun h => hd (Std.HashSet.mem_toList.mp h)) s hs).trans hcredit)
  exact code_last hdeleted (code_scan hdeleted (fun _ b h => sweepStep_keep_code hsize h b))

private theorem transaction_code_after {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {next : BlockOutput}
    {a : Address} {code : ByteArray} (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none) (hc : q.getCode a = code)
    (h : Transaction.run block q bout tx index = .ok (run, next))
    (safe : ∀ root, run.messageResult.enteredRoot = some root →
      ∀ v ∈ root.run.visits, v.node.start.context.recipient = a →
        v.node.start.getOp ≠ some (.halt .selfdestruct)) :
    run.state.getCode a = code ∧ a ∉ (run.messageResult.settlement run.entry).accountsToDelete := by
  rw [← txSettledState_of_run h]
  unfold Transaction.run at h
  obtain ⟨admitted, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨message, hm, h⟩ := Except.bind_eq_ok h
  obtain ⟨hin, hb, hcode⟩ := transaction_prepare_code hsize hc hp
  have hinit : a ∉ prepared.input.checkpoint.selfDestructs := by
    unfold Transaction.prepare at hp
    obtain ⟨_, _, hp⟩ := Except.bind_eq_ok hp
    cases hp
    exact Std.HashSet.not_mem_emptyWithCapacity
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  obtain ⟨hc', hd'⟩ := topLevel_settlement_code_noDeletion hsize hnd (by rw [hb]; exact hn) hin
    hcode hinit (Except.mapError_eq_ok_iff.mp hm) safe
  exact ⟨txSettledState_keep_code hsize hc' hd', hd'⟩

private theorem systemRun_code_after {block : BlockContext} {q : State} {target a : Address}
    {data : Bytes} {sr : SystemCall.Result} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none) (hc : q.getCode a = code)
    (h : SystemCall.run block q target (q.getCode target) data = .ok sr)
    (safe : ∀ root, sr.messageResult.enteredRoot = some root →
      ∀ v ∈ root.run.visits, v.node.start.context.recipient = a →
        v.node.start.getOp ≠ some (.halt .selfdestruct)) :
    sr.settlement.state.getCode a = code ∧ a ∉ sr.settlement.accountsToDelete := by
  unfold SystemCall.run at h
  obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  exact topLevel_settlement_code_noDeletion hsize hnd hn (systemInput_codeOK _ _ _ _)
    (by unfold TopLevel.systemInput; dsimp only; split <;> exact hc)
    (by unfold TopLevel.systemInput; dsimp only; split <;> exact Std.HashSet.not_mem_emptyWithCapacity)
    hrun safe

/-- The pending deletions produced by an operation's message, if it ran one. -/
def operationDeletions : Body.OperationResult → AddressSet
  | .transaction run => (run.messageResult.settlement run.entry).accountsToDelete
  | .systemCall _ _ run | .requestCall _ _ _ run => run.settlement.accountsToDelete
  | _ => .emptyWithCapacity

/-- Starting with nonempty contract code, an accepted operation keeps the code at its next prefix
and leaves the address off the reported deletion set when all its visits at that recipient
exclude `SELFDESTRUCT`. -/
theorem stepRun_code_noDeletion {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {rec : Body.OperationResult} {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : block.rules.stateGas = none) (hc : q.state.getCode a = code)
    (h : Body.stepRecorded block q op = .ok (rec, next))
    (safe : ∀ root, rec.enteredRoot = some root → ∀ v ∈ root.run.visits,
      v.node.start.context.recipient = a → v.node.start.getOp ≠ some (.halt .selfdestruct)) :
    next.state.getCode a = code ∧ a ∉ operationDeletions rec := by
  cases op with
  | transaction tx idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨run, bout⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    exact transaction_code_after hsize hnd hn hc hrun safe
  | systemCall address data idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨bytes, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    exact systemRun_code_after hsize hnd hn hc (Except.mapError_eq_ok_iff.mp hsr) safe
  | requestCall type address idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    unfold SystemCall.runChecked at hsr
    dsimp only at hsr
    split at hsr
    · cases hsr
    · obtain ⟨actual, hactual, hsr⟩ := Except.bind_eq_ok hsr
      split at hsr
      · cases hsr
      · cases hsr
        exact systemRun_code_after hsize hnd hn hc (Except.mapError_eq_ok_iff.mp hactual) safe
  | withdrawals ws idx =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    refine ⟨?_, Std.HashSet.not_mem_emptyWithCapacity⟩
    change (ws.foldl withdrawalStep q.state).getCode a = code
    rw [← scanl_getLast]
    exact code_last hc (code_scan hc (fun _ wd h => code_addBalance hsize h wd.address _))
  | rewards cb reward credits =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    refine ⟨?_, Std.HashSet.not_mem_emptyWithCapacity⟩
    unfold creditAll
    rw [← scanl_getLast]
    have hcredit := code_addBalance hsize hc cb reward.toU256
    exact code_last hcredit (code_scan hcredit (fun _ credit h => code_addBalance hsize h credit.1 _))
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨hc, Std.HashSet.not_mem_emptyWithCapacity⟩
  | buildAccessList =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    cases h
    exact ⟨hc, Std.HashSet.not_mem_emptyWithCapacity⟩
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    exact ⟨hc, Std.HashSet.not_mem_emptyWithCapacity⟩

end Blanc.Chain
