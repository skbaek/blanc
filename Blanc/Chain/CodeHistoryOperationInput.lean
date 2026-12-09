import Blanc.Chain.CodeHistoryEffects

/-! Native transaction and system-message inputs at the points recorded in a body operation. -/

namespace Blanc.Chain

open Jaune

/-- The preparation and message execution behind an accepted transaction's recorded input. -/
theorem transaction_run_input {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {output : BlockOutput}
    (h : Transaction.run block q bout tx index = .ok (run, output)) :
    ∃ admitted prepared, Transaction.prepare block q admitted tx = .ok prepared ∧
      run.entry = prepared.input ∧ TopLevel.run run.entry = .ok run.messageResult := by
  unfold Transaction.run at h
  obtain ⟨admitted, _, h⟩ := Except.bind_eq_ok h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  obtain ⟨msg, hm, h⟩ := Except.bind_eq_ok h
  unfold Transaction.settle at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  exact ⟨admitted, prepared, hp, rfl, Except.mapError_eq_ok_iff.mp hm⟩

/-- Preparation records the transaction's initial world and starts with no pending deletions. -/
theorem transaction_prepare_start {block : BlockContext} {q : State} {admitted : Transaction.Admitted}
    {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    (h : Transaction.prepare block q admitted tx = .ok prepared) :
    prepared.input.message.context.tx.originalState = q ∧
      prepared.input.message.context.block = block ∧ InputCodeOK prepared.input ∧
      ∀ a : Address, a ∉ prepared.input.checkpoint.selfDestructs := by
  unfold Transaction.prepare at h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases ht : tx.type.to? <;> simp only [ht, pure, Except.pure] at h <;> cases h
  · refine ⟨rfl, rfl, ?_, fun _ => Std.HashSet.not_mem_emptyWithCapacity⟩
    intro hk
    cases hk
  · exact ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun _ => Std.HashSet.not_mem_emptyWithCapacity⟩

/-- A native system message starts from the current prefix with no pending deletions. -/
theorem systemRun_input {block : BlockContext} {q : State} {target : Address} {data : Bytes}
    {sr : SystemCall.Result} (h : SystemCall.run block q target (q.getCode target) data = .ok sr) :
    sr.input.checkpoint.world.state = q ∧ sr.input.message.context.block = block ∧
      InputCodeOK sr.input ∧ (∀ a : Address, a ∉ sr.input.checkpoint.selfDestructs) ∧
      TopLevel.run sr.input = .ok sr.messageResult := by
  unfold SystemCall.run at h
  obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  refine ⟨?_, ?_, systemInput_codeOK _ _ _ _, ?_, hrun⟩
  · unfold TopLevel.systemInput
    dsimp only
    split <;> rfl
  · rfl
  · intro
    unfold TopLevel.systemInput
    dsimp only
    split <;> exact Std.HashSet.not_mem_emptyWithCapacity

/-- A successful checked request call has the same accepted native system-message run. -/
theorem requestCall_native {block : BlockContext} {q : State} {target : Address}
    {sr : SystemCall.Result} (h : SystemCall.runChecked block q target [] = .ok sr) :
    SystemCall.run block q target (q.getCode target) [] = .ok sr := by
  unfold SystemCall.runChecked at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨run, hr, h⟩ := Except.bind_eq_ok h
    split at h
    · cases h
    · cases h
      exact Except.mapError_eq_ok_iff.mp hr

end Blanc.Chain
