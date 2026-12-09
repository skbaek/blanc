import Blanc.Chain.CodeHistoryConstructor

/-! The actual prepared message's block and direct code choice, read at its checkpoint. -/

namespace Blanc.Chain

open Jaune

theorem prepare_checkpoint_code {input : TopLevel.Input} {m : Message} {cp : Frame.State}
    {refund : Nat} {a : Address} {code : ByteArray}
    (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (hnonempty : code.size ≠ 0) (hnondesignator : ¬ isValidDelegation code)
    (hc : cp.world.state.getCode a = code)
    (hp : TopLevel.prepare input = .ok (.frame m cp refund)) :
    (m.context.recipient = a → m.context.code = code) ∧
      (m.kind = .call ∨ m.context.recipient ≠ a) := by
  have hfresh := top_create_fresh input m cp refund hp
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at hp
  split at hp
  · rename_i hk
    split at hp
    · cases hp
    · cases hp
      have hne : input.message.context.recipient ≠ a := by
        intro h
        have hf := hfresh hk
        rw [h] at hf
        unfold accountHasCodeOrNonce at hf
        have he : code.isEmpty = false :=
          Bool.eq_false_iff.mpr fun hh => hnonempty (beq_iff_eq.mp hh)
        simp only [hc, he, Bool.not_false, Bool.or_true, reduceCtorEq] at hf
      exact ⟨fun he => (hne he).elim, .inr hne⟩
  · rename_i hk
    obtain ⟨⟨authorized, authRefund⟩, ha, hp⟩ := Except.bind_eq_ok hp
    cases hp
    obtain ⟨haddr, hmsg⟩ := hin hk
    have hcode := (applyAuthorizations_code ha haddr hmsg).2
    have hkind : authorized.message.kind = .call := (applyAuthorizations_kind ha).trans hk
    unfold TopLevel.resolveCodeDelegation at hc ⊢
    dsimp only at hc ⊢
    cases hdelegate : authorized.message.context.block.rules.delegatedCodeAddress authorized.message.context.code with
    | none =>
      rw [hdelegate] at hc
      exact ⟨fun h => hcode.trans (h ▸ hc), .inl hkind⟩
    | some address =>
      rw [hdelegate] at hc
      change authorized.checkpoint.world.state.getCode a = code at hc
      refine ⟨fun h => ?_, .inl hkind⟩
      have htarget : authorized.message.context.code = code := hcode.trans (h ▸ hc)
      rw [htarget, delegatedCodeAddress_of_not_valid _ hnondesignator] at hdelegate
      cases hdelegate

theorem prepare_checkpoint_block {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    (hn : input.message.context.block.rules.stateGas = none)
    (hp : TopLevel.prepare input = .ok (.frame m cp refund)) :
    m.context.block = input.message.context.block := by
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at hp
  split at hp
  · split at hp <;> cases hp
    rfl
  · obtain ⟨⟨authorized, _⟩, ha, hp⟩ := Except.bind_eq_ok hp
    cases hp
    have hb : authorized.message.context.block = input.message.context.block := by
      unfold TopLevel.applyAuthorizations at ha
      split at ha
      · cases ha; rfl
      · obtain ⟨⟨mid, _⟩, hl, ha⟩ := Except.bind_eq_ok ha
        dsimp only at ha
        split at ha
        · cases ha
        · cases ha
          show mid.message.context.block = input.message.context.block
          rw [authorizationLoop_message hl]
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split <;> exact hb

/-- The executing root uses the block of its actual message input and the prepared context. -/
theorem topLevel_root_context {input : TopLevel.Input} {run : TopLevel.Result} {root : TopLevel.Execution}
    (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.run input = .ok run) (hr : run.execution? = some root) :
    root.running.context = root.frame.message.context ∧ root.running.context.block.rules.stateGas = none := by
  obtain ⟨⟨refund, hp⟩, he⟩ := topLevel_root_prepared h hr
  have hctx := (Frame.enterWith_run he).2.1
  exact ⟨hctx, by rw [hctx, prepare_checkpoint_block hn hp]; exact hn⟩

end Blanc.Chain
