import Blanc.Chain.NonceRun
import Blanc.Chain.PlainKept

/-! A positive account nonce bound survives a top-level result and the final transaction state,
and is in force at every tried call in an execution entered from the prepared checkpoint. -/

namespace Blanc.Chain

open Jaune CallView

theorem NonceAtLeast.addBalance {a : Address} {n : Nat} {s : State}
    (h : NonceAtLeast a n s) (hn : 0 < n) (b : Address) (v : U256) :
    NonceAtLeast a n (s.addBalance b v) :=
  h.setBalance hn b _

/-- Successful execution keeps the bound at the top-level checkpoint. The prepared CREATE
collision check supplies the disjointness premise for a creation. -/
theorem runTop_nonce_atLeast {f : Frame} {a : Address} {n : Nat}
    {out : Bytes} {gas : Nat} {meter : StateGasMeter} {w : World} {sub : Substate} {trail : Trail}
    (legacy : f.message.context.block.rules.stateGas = none) (hn : 0 < n)
    (h : NonceAtLeast a n f.checkpoint.world.state)
    (hd : f.message.kind = .call ∨ f.message.context.recipient ≠ a)
    (hrun : f.runTop = .ok (.success out gas meter w sub trail)) :
    NonceAtLeast a n w.state := by
  have keeps := enterWith_keeps_account a f f.checkpoint (.inl (h.nonce_ne_zero hn)) hd
  rw [Frame.runTop_eq] at hrun
  split at hrun
  · rename_i _ henter
    rw [hrun] at henter
    exact h.of_accountKept (keeps.2 _ _ _ _ _ _ henter)
  · rename_i running henter
    obtain ⟨e, he, hs⟩ := Except.bind_eq_ok hrun
    have hctx := (Frame.enterWith_run henter).2.1
    have hEntry := h.of_accountKept (keeps.1 running henter)
    have hExit := frame_raw_nonce_atLeast (Frame.Run.canonical running) hn
      (by rw [hctx]; exact legacy) hEntry he
    exact hExit.of_accountKept ((settle_world hs).2 a hd)

/-- The accepted frame's settlement transports a bound established by preparation, including
a bound that preparation strengthened. -/
theorem prepared_settlement_nonce_atLeast {input : TopLevel.Input} {m : Message} {cp : Frame.State}
    {refund : Nat} {top : Frame.Result} {a : Address} {n : Nat}
    (legacy : input.message.context.block.rules.stateGas = none)
    (honly : input.message.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hn : 0 < n) (hcp : NonceAtLeast a n cp.world.state)
    (hdel : a ∉ input.checkpoint.selfDestructs) (hcreated : a ∉ input.checkpoint.createdAccounts)
    (hp : TopLevel.prepare input = .ok (.frame m cp refund))
    (htop : (Frame.mk m cp).runTop = .ok top) :
    NonceAtLeast a n ((TopLevel.Result.frame ⟨m, cp⟩ refund top).settlement input).state ∧
      a ∉ ((TopLevel.Result.frame ⟨m, cp⟩ refund top).settlement input).accountsToDelete := by
  cases top with
  | halt | revert =>
    simp only [TopLevel.Result.settlement, legacy]
    exact ⟨hcp, Std.HashSet.not_mem_emptyWithCapacity⟩
  | success out gas meter w sub trail =>
    simp only [TopLevel.Result.settlement, legacy]
    have hb := prepare_checkpoint_block legacy hp
    have hcpDel : a ∉ cp.selfDestructs := fun ha => hdel ((prepare_deletions_noStateGas legacy hp) ▸ ha)
    have hcpCr : a ∉ cp.createdAccounts := fun ha => hcreated ((prepare_created_noStateGas legacy hp) ▸ ha)
    have hdep := prepared_dep_of_nonce (hcp.nonce_ne_zero hn) hp
    have hm : m.context.block.rules.stateGas = none := by rw [hb]; exact legacy
    have hd := (runTop_nonce (f := ⟨m, cp⟩) hm (by rw [hb]; exact honly)
      (hcp.nonce_ne_zero hn) rfl hcpDel hcpCr hdep htop).2.2
    exact ⟨runTop_nonce_atLeast hm hn hcp hdep htop, hd⟩

/-- The actual top-level settlement retains a positive nonce bound and leaves the account outside
the deletion set. The caller supplies the bound across preparation, which can run authorizations. -/
theorem topLevel_settlement_nonce_atLeast {input : TopLevel.Input} {run : TopLevel.Result}
    {a : Address} {n : Nat}
    (legacy : input.message.context.block.rules.stateGas = none)
    (honly : input.message.context.block.rules.settlement.selfdestructOnlyCreated = true)
    (hn : 0 < n) (hinput : NonceAtLeast a n input.checkpoint.world.state)
    (hprep : ∀ {m cp refund}, TopLevel.prepare input = .ok (.frame m cp refund) →
      NonceAtLeast a n cp.world.state)
    (hdel : a ∉ input.checkpoint.selfDestructs) (hcreated : a ∉ input.checkpoint.createdAccounts)
    (hrun : TopLevel.run input = .ok run) :
    NonceAtLeast a n (run.settlement input).state ∧ a ∉ (run.settlement input).accountsToDelete := by
  unfold TopLevel.run at hrun
  obtain ⟨prepared, hp, hrun⟩ := Except.bind_eq_ok hrun
  cases prepared with
  | refused refusal =>
    cases hrun
    cases refusal <;> exact ⟨hinput, Std.HashSet.not_mem_emptyWithCapacity⟩
  | frame m cp refund =>
    change (Frame.mk m cp).runTop.map (.frame ⟨m, cp⟩ refund) = .ok run at hrun
    obtain ⟨top, htop, rfl⟩ := map_ok_source hrun
    exact prepared_settlement_nonce_atLeast legacy honly hn (hprep hp) hdel hcreated hp htop

/-- If a positive nonce bound survives the top-level result and the account is outside the
deletion set, the final fee credits, deletion scan and sweep preserve the bound. -/
theorem txSettledState_nonce_atLeast {run : Transaction.Result} {a : Address} {n : Nat}
    (hn : 0 < n) (h : NonceAtLeast a n (run.messageResult.settlement run.entry).state)
    (hd : a ∉ (run.messageResult.settlement run.entry).accountsToDelete) :
    NonceAtLeast a n (txSettledState run) := by
  have kept := txSettledState_keptAs (h.nonce_ne_zero hn) ⟨rfl, rfl⟩ hd
  unfold NonceAtLeast
  rw [kept.1]
  exact h

/-- Preparing a running top-level execution establishes the checkpoint's nonce bound at the
root call start and at every nested call tried under that execution. -/
theorem prepared_call_starts_nonce_atLeast {input : TopLevel.Input} {f : Frame} {refund : Nat}
    {execution : TopLevel.Execution} {a : Address} {n : Nat}
    (hn : 0 < n) (h : NonceAtLeast a n f.checkpoint.world.state)
    (htop : TopLevel.prepare input = .ok (.frame f.message f.checkpoint refund))
    (hex : f.topLevelExecution? = some execution)
    (legacy : f.message.context.block.rules.stateGas = none) :
    NonceAtLeast a n execution.running.state.world.state ∧
      ∀ made inside after, Item.call made inside after ∈ everywhere (tried execution.run) →
        NonceAtLeast a n made.start.state := by
  have hdep := prepared_dep_of_nonce (h.nonce_ne_zero hn) htop
  obtain ⟨running, hentry, rfl⟩ := Frame.topLevelExecution?_eq_some hex
  have hctx := (Frame.enterWith_run hentry).2.1
  have hEntry := h.of_accountKept
    ((enterWith_keeps_account a f f.checkpoint (.inl (h.nonce_ne_zero hn)) hdep).1 running hentry)
  have hlegacy : running.context.block.rules.stateGas = none := by rw [hctx]; exact legacy
  exact ⟨hEntry, tried_starts_nonce_atLeast (TopLevel.Execution.ofEntry f running hentry).run hn
    hlegacy hEntry⟩

end Blanc.Chain
