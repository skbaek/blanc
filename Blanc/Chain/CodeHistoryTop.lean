import Blanc.Chain.CodeHistoryFrame
import Blanc.Chain.RecipientsFacts

/-!
# Code at top-level history entries without state gas

Transaction fees do not replace code, EIP-7702 authorisations keep contract
code, and delegation selects different code without changing the recipient.
A creation that enters has passed its address-collision check.
-/

namespace Blanc.Chain

open Jaune

private theorem applyAuthorizations_keeps_code {a : Address} {code : ByteArray}
    {input result : TopLevel.Input} {refund : Nat}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hcode : input.checkpoint.world.state.getCode a = code)
    (h : TopLevel.applyAuthorizations input = .ok (result, refund)) :
    result.checkpoint.world.state.getCode a = code ∧
      result.message.context.block = input.message.context.block := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h
    exact ⟨hcode, rfl⟩
  · obtain ⟨⟨mid, refundMid⟩, hloop, h⟩ := Except.bind_eq_ok h
    have hc : HoldsContractCode input.checkpoint.world a := by
      change (input.checkpoint.world.state.getCode a).size ≠ 0 ∧
        ¬ isValidDelegation (input.checkpoint.world.state.getCode a)
      rw [hcode]
      exact ⟨hsize, hnd⟩
    have hm := (authorizations_keep a _ input mid _ refundMid hc hloop).code
    dsimp only at h
    split at h
    · cases h
    · cases h
      refine ⟨hm.trans hcode, ?_⟩
      show mid.message.context.block = _
      rw [authorizationLoop_message hloop]

theorem delegatedCodeAddress_of_not_valid {code : ByteArray} (rules : ForkRules)
    (hnd : ¬ isValidDelegation code) : rules.delegatedCodeAddress code = none := by
  by_cases h : rules.delegationEnabled = true
  · rw [ForkRules.delegatedCodeAddress_enabled h, getDelegatedCodeAddress, ite_eq_right hnd]
  · exact ForkRules.delegatedCodeAddress_disabled (Bool.eq_false_iff.mpr h) code

/-- Authorisation and code selection keep the account's stored code. A prepared message whose
recipient is that account uses its code, and a creation has a different recipient. -/
theorem prepare_code_noStateGas {a : Address} {code : ByteArray}
    {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (hcode : input.checkpoint.world.state.getCode a = code)
    (hp : TopLevel.prepare input = .ok (.frame m cp refund)) :
    cp.world.state.getCode a = code ∧ (m.context.recipient = a → m.context.code = code) ∧
      (m.kind = .call ∨ m.context.recipient ≠ a) ∧ m.context.block = input.message.context.block := by
  have hfresh := top_create_fresh input m cp refund hp
  simp only [TopLevel.prepare, hn] at hp
  change TopLevel.prepareWithoutStateGas input = _ at hp
  unfold TopLevel.prepareWithoutStateGas at hp
  split at hp
  · rename_i hk
    split at hp
    · cases hp
    · cases hp
      have hne : input.message.context.recipient ≠ a := by
        intro h
        have hc := hfresh hk
        rw [h] at hc
        unfold accountHasCodeOrNonce at hc
        have he : code.isEmpty = false :=
          Bool.eq_false_iff.mpr fun h => hsize (beq_iff_eq.mp h)
        simp only [hcode, he, Bool.not_false, Bool.or_true, reduceCtorEq] at hc
      exact ⟨hcode, fun h => (hne h).elim, .inr hne, rfl⟩
  · rename_i hk
    obtain ⟨⟨authorized, authRefund⟩, ha, hp⟩ := Except.bind_eq_ok hp
    cases hp
    obtain ⟨haddr, hmsg⟩ := hin hk
    have hc := (applyAuthorizations_code ha haddr hmsg).2
    obtain ⟨hkept, hb⟩ := applyAuthorizations_keeps_code hsize hnd hcode ha
    have hkind : authorized.message.kind = .call := (applyAuthorizations_kind ha).trans hk
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split
    · exact ⟨hkept, fun hr => hc.trans (hr ▸ hkept), .inl hkind, hb⟩
    · rename_i delegate hdel
      refine ⟨hkept, fun hr => ?_, .inl hkind, hb⟩
      have htarget : authorized.message.context.code = code := hc.trans (hr ▸ hkept)
      rw [htarget, delegatedCodeAddress_of_not_valid _ hnd] at hdel
      cases hdel

/-- An actual top-level code entry carries the protected code through checkpoint and entry and
has the matching execution code when its recipient is the account. -/
structure RootCodeAt (root : TopLevel.Execution) (a : Address) (code : ByteArray) : Prop where
  checkpoint : root.frame.checkpoint.world.state.getCode a = code
  entry : root.running.state.world.state.getCode a = code
  executes : root.running.context.recipient = a → root.running.context.code = code
  depositOther : root.frame.message.kind = .call ∨ root.frame.message.context.recipient ≠ a
  pcZero : root.running.pc = 0
  noStateGas : root.running.context.block.rules.stateGas = none

theorem enterWith_keeps_code {a : Address} {code : ByteArray} {f : Frame}
    {start : Frame.State} {r : Frame.Running}
    (hsize : code.size ≠ 0) (hc : f.checkpoint.world.state.getCode a = code)
    (hdep : f.message.kind = .call ∨ f.message.context.recipient ≠ a)
    (he : enterWith f start = .run r) : r.state.world.state.getCode a = code := by
  have hsetup : AccountKept a f.checkpoint.world f.enteredWorld := by
    unfold Frame.enteredWorld
    cases hk : f.message.kind with
    | call => exact AccountKept.refl _ _
    | create =>
      rw [hk] at hdep
      rcases hdep with h | h
      · cases h
      · exact createSetUp_kept h
  have hprot : f.checkpoint.world.state.Protected a := by
    right
    change (f.checkpoint.world.state.getCode a).size ≠ 0
    rwa [hc]
  unfold enterWith at he
  rcases ht : f.message.transfer f.enteredWorld with fault | world <;> simp only [ht] at he
  · cases he
  · have hw := (hsetup.trans (transfer_kept (hsetup.prot hprot) ht)).code.trans hc
    rcases haddr : f.message.codeAddress with _ | address <;> simp only [haddr] at he
    · cases he
      exact hw
    · split at he
      · cases he
      · cases he
        exact hw

/-- Top-level interpreter entry takes the prepared message's context. A transfer keeps nonempty
code and a creation's setup affects only its own recipient. -/
theorem topLevel_root_code_noStateGas {a : Address} {code : ByteArray}
    {input : TopLevel.Input} {run : TopLevel.Result} {root : TopLevel.Execution}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (hcode : input.checkpoint.world.state.getCode a = code)
    (accepted : TopLevel.run input = .ok run) (entry : run.execution? = some root) :
    RootCodeAt root a code := by
  unfold TopLevel.run at accepted
  obtain ⟨prepared, hp, accepted⟩ := Except.bind_eq_ok accepted
  cases prepared with
  | refused => cases accepted; cases entry
  | frame message checkpoint refund =>
    obtain ⟨hck, hmsg, hdep, hb⟩ := prepare_code_noStateGas hsize hnd hn hin hcode hp
    simp only [TopLevel.Prepared.toPreparation, TopLevel.Preparation.run] at accepted
    cases htop : Frame.runTop ⟨message, checkpoint⟩ with
    | error e => rw [htop] at accepted; cases accepted
    | ok top =>
      rw [htop] at accepted
      cases accepted
      have hroot := Frame.runTop_root htop
      cases hr : top.root with
      | none => simp only [TopLevel.Result.execution?, hr, Option.map_none, reduceCtorEq] at entry
      | some running =>
        simp only [TopLevel.Result.execution?, hr, Option.map_some, Option.some.injEq] at entry
        subst root
        rw [hr] at hroot
        cases he : enterWith ⟨message, checkpoint⟩ checkpoint with
        | done => rw [he] at hroot; cases hroot
        | run r =>
          rw [he] at hroot
          cases hroot
          obtain ⟨hpc, hctx, _⟩ := Frame.enterWith_run he
          refine ⟨hck, enterWith_keeps_code hsize hck hdep he, fun ha => ?_, hdep, hpc, ?_⟩
          · change running.context.recipient = a at ha
            change running.context.code = code
            rw [hctx] at ha ⊢
            exact hmsg ha
          · change running.context.block.rules.stateGas = none
            rw [hctx]
            change message.context.block.rules.stateGas = none
            rw [hb]
            exact hn

/-- Transaction preparation builds a direct recipient input and keeps nonempty account code
through the nonce increment and fee debit. -/
theorem transaction_prepare_code {block : BlockContext} {state : State}
    {admitted : Transaction.Admitted} {tx : Jaune.Transaction} {prepared : Transaction.Prepared}
    {a : Address} {code : ByteArray} (hsize : code.size ≠ 0) (hcode : state.getCode a = code)
    (hp : Transaction.prepare block state admitted tx = .ok prepared) :
    InputCodeOK prepared.input ∧ prepared.input.message.context.block = block ∧
      prepared.input.checkpoint.world.state.getCode a = code := by
  unfold Transaction.prepare at hp
  obtain ⟨feePaid, hfee, hp⟩ := Except.bind_eq_ok hp
  have hbalance : ∃ fee, (state.incrementNonce admitted.sender).subtractBalance admitted.sender fee =
      some feePaid := by
    unfold Option.toExcept at hfee
    split at hfee
    · cases hfee
    · cases hfee
      exact ⟨_, by assumption⟩
  obtain ⟨fee, hfee⟩ := hbalance
  have hc : (state.incrementNonce admitted.sender).getCode a = code := by
    change ((state.incrementNonce admitted.sender).get a).code = code
    by_cases hs : admitted.sender = a
    · rw [hs, State.incrementNonce_get_code]
      exact hcode
    · rw [show (state.incrementNonce admitted.sender).get a = state.get a from
        State.get_writeAccount_ne _ _ hs _]
      exact hcode
  have hprot : (state.incrementNonce admitted.sender).Protected a := by
    right
    change ((state.incrementNonce admitted.sender).getCode a).size ≠ 0
    rwa [hc]
  have hpaid : feePaid.getCode a = code := by
    rw [(State.of_subtractBalance hfee).2]
    exact (State.setBalance_get_protected hprot admitted.sender _).2.1.trans hc
  cases ht : tx.type.to? <;> simp only [ht, pure, Except.pure] at hp <;> cases hp
  · refine ⟨?_, rfl, hpaid⟩
    intro hk
    cases hk
  · exact ⟨fun _ => ⟨rfl, rfl⟩, rfl, hpaid⟩

private theorem systemRun_root_code {block : BlockContext} {state : State} {target a : Address}
    {inputData : Bytes} {sr : SystemCall.Result} {root : TopLevel.Execution} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code) (hn : block.rules.stateGas = none)
    (hcode : state.getCode a = code)
    (h : SystemCall.run block state target (state.getCode target) inputData = .ok sr)
    (hr : sr.messageResult.execution? = some root) : RootCodeAt root a code := by
  unfold SystemCall.run at h
  obtain ⟨run, hrun, h⟩ := Except.bind_eq_ok h
  obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
  cases h
  exact topLevel_root_code_noStateGas hsize hnd (by
    change block.rules.stateGas = none
    exact hn) (systemInput_codeOK _ _ _ _) (by
    unfold TopLevel.systemInput
    dsimp only
    split <;> exact hcode) hrun hr

/-- Every actual top-level interpreter root selected by a body operation inherits nonempty
contract code from the operation's starting world, and runs it if its recipient is the account. -/
theorem stepRun_root_code {block : BlockContext} {q : Jaune.Body.InterimResult} {op : BodyOperation}
    {rec : Body.OperationResult} {next : Jaune.Body.InterimResult} {root : TopLevel.Execution} {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code) (hn : block.rules.stateGas = none)
    (hcode : q.state.getCode a = code)
    (h : Body.stepRecorded block q op = .ok (rec, next)) (hr : rec.execution? = some root) :
    RootCodeAt root a code := by
  cases op with
  | transaction tx index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨⟨trun, bout⟩, htr, h⟩ := Except.bind_eq_ok h
    cases h
    unfold Transaction.run at htr
    obtain ⟨admitted, _, htr⟩ := Except.bind_eq_ok htr
    obtain ⟨prepared, hp, htr⟩ := Except.bind_eq_ok htr
    obtain ⟨message, hm, settled⟩ := Except.bind_eq_ok htr
    obtain ⟨hin, hb, hc⟩ := transaction_prepare_code hsize hcode hp
    unfold Transaction.settle at settled
    obtain ⟨_, _, settled⟩ := Except.bind_eq_ok settled
    cases settled
    exact topLevel_root_code_noStateGas hsize hnd (by rw [hb]; exact hn) hin hc (Except.mapError_eq_ok_iff.mp hm) hr
  | systemCall address data index =>
    simp only [Body.stepRecorded, Body.stepWith] at h
    obtain ⟨_, _, h⟩ := Except.bind_eq_ok h
    obtain ⟨sr, hsr, h⟩ := Except.bind_eq_ok h
    cases h
    exact systemRun_root_code hsize hnd hn hcode (Except.mapError_eq_ok_iff.mp hsr) hr
  | requestCall type address index =>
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
        exact systemRun_root_code hsize hnd hn hcode (Except.mapError_eq_ok_iff.mp hactual) hr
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

end Blanc.Chain
