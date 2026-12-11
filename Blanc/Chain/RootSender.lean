import Blanc.Chain.RootCallerCode
import Blanc.Chain.RunFacts
import Blanc.Chain.PlainBalance

/-!
# Who sends a recorded root

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC proxy's upgraders). Every root of a
block (no state gas) is sent by the system address (a system or request call), or by an account
that holds at most a delegation designator where the root is entered: a transaction's sender, which
Jaune's admission accepts only with empty code or a designator (`checkTransactionSenderCode`,
`senderNotEoa`, EIP-3607). So no root is sent by an account holding code longer than a designator
where the root is entered (`root_caller_ne_of_code`).
-/

namespace Blanc.Chain

open Jaune

private theorem root_of_topLevel {input : TopLevel.Input} {run : TopLevel.Result}
    {root : TopLevel.Execution} (hn : input.message.context.block.rules.stateGas = none)
    (htop : TopLevel.run input = .ok run) (hr : run.execution? = some root) :
    root.running.context.caller = input.message.context.caller ∧
      ∀ a, AtMostDesignator a input.checkpoint.world.state →
        AtMostDesignator a root.running.state.world.state := by
  obtain ⟨⟨_, hp⟩, _⟩ := topLevel_root_prepared htop hr
  obtain ⟨hc, hd⟩ := topLevel_prepare_designator hn hp
  refine ⟨by rw [(topLevel_root_context hn htop hr).1, hc], fun a ha => ?_⟩
  exact root_entry_designator htop hr (hd a ha)

private theorem system_root {block : BlockContext} {q : State} {target : Address} {data : Bytes}
    {sr : SystemCall.Result} (hn : block.rules.stateGas = none)
    (h : SystemCall.run block q target (q.getCode target) data = .ok sr)
    {root : TopLevel.Execution} (hr : sr.messageResult.execution? = some root) :
    root.running.context.caller = systemAddress := by
  obtain ⟨-, hblock, -, -, htop⟩ := systemRun_input h
  rw [(root_of_topLevel (by rw [hblock]; exact hn) htop hr).1, systemRun_input_eq h]
  rfl

/-- **The sender of a recorded root** (no state gas): the system address, or an account holding at
most a designator where the root is entered. -/
theorem root_caller_designator {cfg : ChainConfig} (r : Block.Run cfg)
    (hf : r.fork.ruleSet.stateGas = none) {root : TopLevel.Execution} (hroot : root ∈ r.body.executions) :
    root.running.context.caller = systemAddress ∨
      AtMostDesignator root.running.context.caller root.running.state.world.state := by
  have hex := r.run_eq
  unfold Block.runBodyRecorded at hex
  obtain ⟨decoded, _, hex⟩ := Except.bind_eq_ok hex
  obtain ⟨⟨ops, final⟩, hbody, hex⟩ := Except.bind_eq_ok hex
  unfold Block.BodyRecord.executions at hroot
  rw [← Except.ok.inj hex] at hroot
  obtain ⟨rec, hrec, hr⟩ := List.mem_filterMap.mp hroot
  obtain ⟨q, op, next, h⟩ := body_run_records hbody _ hrec
  have hn : (initBlockContext r.fork r.parent r.block.header).rules.stateGas = none := hf
  generalize initBlockContext r.fork r.parent r.block.header = block at h hn
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨trun, bo⟩, htr, h⟩ := Except.bind_eq_ok h
    cases h
    unfold Transaction.run at htr
    obtain ⟨admitted, had, htr⟩ := Except.bind_eq_ok htr
    obtain ⟨prepared, hp, htr⟩ := Except.bind_eq_ok htr
    obtain ⟨msg, hm, htr⟩ := Except.bind_eq_ok htr
    unfold Transaction.settle at htr
    obtain ⟨_, _, htr⟩ := Except.bind_eq_ok htr
    cases htr
    have htop := Except.mapError_eq_ok_iff.mp hm
    obtain ⟨-, hblock, -, -⟩ := transaction_prepare_start hp
    obtain ⟨hcaller, -, hcode, -⟩ := transaction_prepare_etherCuts hp
    obtain ⟨hrc, hdes⟩ := root_of_topLevel (by rw [hblock]; exact hn) htop hr
    refine .inr ?_
    rw [hrc, hcaller]
    refine hdes _ ⟨transaction_prepare_sender_nonce hp (transaction_admitted_sender_nonce had), ?_⟩
    rw [hcode]
    rcases transaction_admitted_sender_code had with hempty | hdelegate
    · rw [beq_iff_eq.mp hempty]; exact Nat.zero_le _
    · rw [hdelegate.1]; exact Nat.le_refl _
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    exact .inl (system_root hn (Except.mapError_eq_ok_iff.mp hsr) hr)
  | requestCall type address index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    exact .inl (system_root hn (requestCall_native hsr) hr)
  | withdrawals ws index => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | depositRequests =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; cases hr
  | rewards c m cr => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | buildAccessList => simp only [Body.stepRecorded, Body.stepWith] at h; cases h; cases hr
  | checkAccessListLimit =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    cases h; cases hr

/-- **No root is sent by an account holding code longer than a designator where the root is
entered** (no state gas), unless that account is the system address. -/
theorem root_caller_ne_of_code {cfg : ChainConfig} (r : Block.Run cfg)
    (hf : r.fork.ruleSet.stateGas = none) {root : TopLevel.Execution} (hroot : root ∈ r.body.executions)
    {a : Address} (hsys : systemAddress ≠ a)
    (hcode : 23 < (root.running.state.world.state.getCode a).size) : root.running.context.caller ≠ a := by
  intro he
  rcases root_caller_designator r hf hroot with h | h
  · exact hsys (h.symm.trans he)
  · rw [he] at h
    exact absurd h.2 (by omega)

end Blanc.Chain
