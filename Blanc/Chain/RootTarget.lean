import Blanc.Chain.CodeHistoryOperationInput
import Blanc.Chain.CodeHistoryTopCut
import Blanc.Chain.PlainBalance
import Blanc.Chain.RunFacts

/-! The destination of a transaction, system call or request call at the root it enters. -/

namespace Blanc.Chain

open Jaune

private theorem applyAuthorizations_target {input authorized : TopLevel.Input} {refund : Nat}
    (h : TopLevel.applyAuthorizations input = .ok (authorized, refund))
    (htarget : input.message.target = some input.message.context.recipient) :
    authorized.message.target = some authorized.message.context.recipient := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h
    exact htarget
  · obtain ⟨⟨mid, _⟩, hloop, h⟩ := Except.bind_eq_ok h
    dsimp only at h
    split at h
    · cases h
    · cases h
      change mid.message.target = some mid.message.context.recipient
      rw [authorizationLoop_message hloop]
      exact htarget

private theorem topLevel_prepare_target {input : TopLevel.Input} {m : Message}
    {cp : Frame.State} {refund : Nat} (hn : input.message.context.block.rules.stateGas = none)
    (htarget : input.message.kind = .call → input.message.target = some input.message.context.recipient)
    (hp : TopLevel.prepare input = .ok (.frame m cp refund)) (hk : m.kind = .call) :
    m.target = some m.context.recipient := by
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at hp
  split at hp
  · split at hp <;> cases hp
    exact htarget hk
  · rename_i hcall
    obtain ⟨⟨authorized, _⟩, ha, hp⟩ := Except.bind_eq_ok hp
    cases hp
    have htarget' := applyAuthorizations_target ha (htarget hcall)
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split <;> exact htarget'

/-- A prepared transaction's call targets its recipient, including when EIP-7702 selects
code at a delegate address. -/
theorem transaction_prepared_target {block : BlockContext} {q : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    {m : Message} {cp : Frame.State} {refund : Nat} (hn : block.rules.stateGas = none)
    (hprep : Transaction.prepare block q admitted tx = .ok prepared)
    (hp : TopLevel.prepare prepared.input = .ok (.frame m cp refund)) (hk : m.kind = .call) :
    m.target = some m.context.recipient := by
  obtain ⟨-, hb, -, -⟩ := transaction_prepare_start hprep
  refine topLevel_prepare_target (hb ▸ hn) ?_ hp hk
  unfold Transaction.prepare at hprep
  obtain ⟨_, _, hprep⟩ := Except.bind_eq_ok hprep
  cases htarget : tx.type.to? <;> simp only [htarget, pure, Except.pure] at hprep <;> cases hprep
  · intro hcall
    cases hcall
  · intro
    rfl

private theorem transaction_root_target {block : BlockContext} {q : State} {bout : BlockOutput}
    {tx : Jaune.Transaction} {index : Nat} {run : Transaction.Result} {output : BlockOutput}
    {root : TopLevel.Execution} (hn : block.rules.stateGas = none)
    (h : Transaction.run block q bout tx index = .ok (run, output))
    (hr : run.messageResult.execution? = some root) (hk : root.frame.message.kind = .call) :
    root.frame.message.target = some root.frame.message.context.recipient := by
  obtain ⟨admitted, prepared, hprep, hentry, htop⟩ := transaction_run_input h
  rw [hentry] at htop
  obtain ⟨⟨refund, hp⟩, _⟩ := topLevel_root_prepared htop hr
  exact transaction_prepared_target hn hprep hp hk

private theorem system_root_target {block : BlockContext} {q : State} {target : Address} {data : Bytes}
    {run : SystemCall.Result} {root : TopLevel.Execution} (hn : block.rules.stateGas = none)
    (h : SystemCall.run block q target (q.getCode target) data = .ok run)
    (hr : run.messageResult.execution? = some root) (hk : root.frame.message.kind = .call) :
    root.frame.message.target = some root.frame.message.context.recipient := by
  obtain ⟨-, hb, -, -, htop⟩ := systemRun_input h
  obtain ⟨⟨refund, hp⟩, _⟩ := topLevel_root_prepared htop hr
  refine topLevel_prepare_target (hb ▸ hn) ?_ hp hk
  rw [systemRun_input_eq h]
  intro
  rfl

private theorem step_recorded_target {block : BlockContext} {q next : Jaune.Body.InterimResult}
    {op : BodyOperation} {record : Body.OperationResult} {root : TopLevel.Execution}
    (hn : block.rules.stateGas = none) (h : Body.stepRecorded block q op = .ok (record, next))
    (hr : record.execution? = some root) (hk : root.frame.message.kind = .call) :
    root.frame.message.target = some root.frame.message.context.recipient := by
  cases op <;> simp only [Body.stepRecorded, Body.stepWith] at h
  case transaction tx index =>
    obtain ⟨⟨run, output⟩, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    exact transaction_root_target hn hrun hr hk
  case systemCall address data index =>
    obtain ⟨bytes, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    exact system_root_target hn (Except.mapError_eq_ok_iff.mp hrun) hr hk
  case requestCall type address index =>
    obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
    cases h
    exact system_root_target hn (requestCall_native hrun) hr hk
  case depositRequests =>
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    cases hr
  case checkAccessListLimit =>
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h
    cases hr
  all_goals cases h; cases hr

/-- Under rules without state gas, every call entered as a recorded body root targets its
recipient, for transactions, system calls and request calls. -/
theorem body_recorded_target {block : BlockContext} {p : Jaune.Body.InterimResult}
    {ops : List BodyOperation} {res : Body.RecordedResult}
    (hn : block.rules.stateGas = none) (h : Body.runRecorded block p ops = .ok res) :
    ∀ root ∈ res.executions, root.frame.message.kind = .call →
      root.frame.message.target = some root.frame.message.context.recipient := by
  intro root hroot hk
  rcases res with ⟨records, final⟩
  obtain ⟨rec, hrec, hr⟩ := List.mem_filterMap.mp hroot
  obtain ⟨q, op, next, hstep⟩ := body_run_records h rec hrec
  exact step_recorded_target hn hstep hr hk

end Blanc.Chain
