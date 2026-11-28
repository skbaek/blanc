import Blanc.Chain.CodeHistoryNoDeletion
import Blanc.Chain.CodeHistoryTop

/-! The code and deletion set of a top-level message's actual settlement. -/

namespace Blanc.Chain

open Jaune

private theorem authorizationStep_deletions {auth : Authorization} {input authorized : TopLevel.Input}
    {refund nextRefund : U256} (h : TopLevel.authorizationStep auth input refund = .ok (authorized, nextRefund)) :
    authorized.checkpoint.selfDestructs = input.checkpoint.selfDestructs := by
  unfold TopLevel.authorizationStep at h
  dsimp only at h
  split_ifs at h
  · cases h; rfl
  · cases h; rfl
  · split at h
    · cases h; rfl
    · cases h
    · split_ifs at h <;> cases h <;> rfl

private theorem authorizationLoop_deletions {auths : List Authorization} {input authorized : TopLevel.Input}
    {refund nextRefund : U256} (h : TopLevel.authorizationLoop auths input refund = .ok (authorized, nextRefund)) :
    authorized.checkpoint.selfDestructs = input.checkpoint.selfDestructs := by
  induction auths generalizing input refund with
  | nil => cases h; rfl
  | cons auth auths ih =>
    unfold TopLevel.authorizationLoop at h
    obtain ⟨⟨mid, midRefund⟩, hs, h⟩ := Except.bind_eq_ok h
    exact (ih h).trans (authorizationStep_deletions hs)

private theorem applyAuthorizations_deletions {input authorized : TopLevel.Input} {refund : Nat}
    (h : TopLevel.applyAuthorizations input = .ok (authorized, refund)) :
    authorized.checkpoint.selfDestructs = input.checkpoint.selfDestructs := by
  unfold TopLevel.applyAuthorizations at h
  split at h
  · cases h; rfl
  · obtain ⟨⟨mid, midRefund⟩, hl, h⟩ := Except.bind_eq_ok h
    dsimp only at h
    split at h
    · cases h
    · cases h
      show mid.checkpoint.selfDestructs = input.checkpoint.selfDestructs
      exact authorizationLoop_deletions hl

/-- Legacy top-level preparation carries the pending deletions through the authorization loop. -/
theorem prepare_deletions_noStateGas {input : TopLevel.Input} {m : Message} {cp : Frame.State} {refund : Nat}
    (hn : input.message.context.block.rules.stateGas = none)
    (h : TopLevel.prepare input = .ok (.frame m cp refund)) :
    cp.selfDestructs = input.checkpoint.selfDestructs := by
  simp only [TopLevel.prepare, hn, TopLevel.prepareWithoutStateGas] at h
  split at h
  · split at h <;> cases h
    rfl
  · obtain ⟨⟨authorized, _⟩, ha, h⟩ := Except.bind_eq_ok h
    cases h
    unfold TopLevel.resolveCodeDelegation
    dsimp only
    split <;> change authorized.checkpoint.selfDestructs = input.checkpoint.selfDestructs <;>
      exact applyAuthorizations_deletions ha

private theorem enterWith_done_code {f : Frame} {s : Frame.State} {a : Address} {code : ByteArray}
    {out gas meter world sub trail} (hsize : code.size ≠ 0)
    (hc : f.checkpoint.world.state.getCode a = code)
    (hdeposit : f.message.kind = .call ∨ f.message.context.recipient ≠ a)
    (h : enterWith f s = .done (.ok (.success out gas meter world sub trail))) :
    world.state.getCode a = code := by
  have hSetup : AccountKept a f.checkpoint.world f.enteredWorld := by
    unfold Frame.enteredWorld
    cases hk : f.message.kind with
    | call => exact AccountKept.refl _ _
    | create => exact createSetUp_kept (hdeposit.resolve_left (by rw [hk]; decide))
  have hprot : f.checkpoint.world.state.Protected a := Or.inr (by
    change (f.checkpoint.world.state.getCode a).size ≠ 0
    rwa [hc])
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | entered <;> simp only [ht] at h
  · cases h
  · rcases ha : f.message.codeAddress with _ | address <;> simp only [ha] at h
    · cases h
    · split at h
      · injection h with hr
        obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hr
        have hcode := ((settle_world hsettle).2 a hdeposit).code
        change world.state.getCode a = e.state.world.state.getCode a at hcode
        rw [(precompile_world_deletions he).1] at hcode
        exact hcode.trans ((hSetup.trans (transfer_kept (hSetup.prot hprot) ht)).code.trans hc)
      · cases h

private theorem map_ok_source {ε α β : Type} {x : Except ε α} {f : α → β} {y : β}
    (h : x.map f = .ok y) : ∃ z, x = .ok z ∧ f z = y := by
  cases x with
  | error e => cases h
  | ok z => cases h; exact ⟨z, rfl, rfl⟩

/-- At the settlement of an accepted message, stored code survives and the address is absent from
the reported deletion set. The initial account has nonempty nondesignating code and an empty
deletion obligation for this address. Only entered visits at its storage recipient require the
opcode exclusion. -/
theorem topLevel_settlement_code_noDeletion {input : TopLevel.Input} {run : TopLevel.Run}
    {a : Address} {code : ByteArray}
    (hsize : code.size ≠ 0) (hnd : ¬ isValidDelegation code)
    (hn : input.message.context.block.rules.stateGas = none) (hin : InputCodeOK input)
    (hc : input.checkpoint.world.state.getCode a = code) (hd : a ∉ input.checkpoint.selfDestructs)
    (h : TopLevel.run input = .ok run)
    (safe : ∀ root, run.enteredRoot = some root →
      ∀ v ∈ root.run.visits, v.node.start.context.recipient = a →
        v.node.start.getOp ≠ some (.halt .selfdestruct)) :
    (run.settlement input).state.getCode a = code ∧ a ∉ (run.settlement input).accountsToDelete := by
  have accepted := h
  unfold TopLevel.run at h
  obtain ⟨prepared, hp, h⟩ := Except.bind_eq_ok h
  cases prepared with
  | refused refusal =>
    cases h
    cases refusal <;> exact ⟨hc, Std.HashSet.not_mem_emptyWithCapacity⟩
  | frame m cp refund =>
    let f : Frame := ⟨m, cp⟩
    obtain ⟨hck, -, hdeposit, hb⟩ := prepare_code_noStateGas hsize hnd hn hin hc hp
    have hnc : m.context.block.rules.stateGas = none := by rw [hb]; exact hn
    have hcd : a ∉ cp.selfDestructs := fun ha => hd ((prepare_deletions_noStateGas hn hp) ▸ ha)
    change f.runTopWithRoot.map (.frame f refund) = .ok run at h
    obtain ⟨top, htop, rfl⟩ := map_ok_source h
    cases hr : top.root with
    | none =>
      have he := Frame.runTopWithRoot_root htop
      rw [hr] at he
      cases henter : enterWith f cp with
      | run r => rw [henter] at he; cases he
      | done res =>
        change (match enterWith f cp with | .done result => result.map _ | .run r => _) = _ at htop
        rw [henter] at htop
        obtain ⟨result, hresult, rfl⟩ := map_ok_source htop
        cases result with
        | halt | revert => simp only [TopLevel.Run.settlement, hn]; exact ⟨hck, Std.HashSet.not_mem_emptyWithCapacity⟩
        | success =>
          rw [hresult] at henter
          simp only [TopLevel.Run.settlement, hn]
          exact ⟨enterWith_done_code hsize hck hdeposit henter,
            fun ha => hcd (enterWith_done_success_deletions hnc henter ▸ ha)⟩
    | some running =>
      let root := Root.ofEntry f running
      have hroot : (TopLevel.Run.frame f refund top).enteredRoot = some root := by
        simp only [TopLevel.Run.enteredRoot, hr, Option.map_some, root]
      have hcode := topLevel_root_code_noStateGas hsize hnd hn hin hc accepted hroot
      have hsettle := Frame.runTopWithRoot_settled htop hr
      have hentry : enterWith f cp = .run running := by
        have he := Frame.runTopWithRoot_root htop
        rw [hr] at he
        cases henter : enterWith f cp with
        | done x => rw [henter] at he; cases he
        | run r => rw [henter] at he; cases he; rfl
      have hraw := frame_raw_noDeletion root.run hcode.noStateGas
        (by
          change a ∉ running.state.substate.selfDestructs
          rw [enterWith_selfDestructs hentry]
          exact hcd) [] true true [] 0
        (fun v hv => safe root hroot v (List.mem_filterMap.mpr ⟨_, hv, rfl⟩))
      have hworld : (settledWorld root).state.getCode a = code := by
        apply root_points_keep_code root 0 hsize hcode.checkpoint hcode.entry hcode.depositOther
          { world := settledWorld root, block := 0, restored := !Frame.settlementCommits root.frame root.outcome,
            deleting := settledDeleting root }
        exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
      change root.settled = .ok top.result at hsettle
      unfold settledWorld at hworld
      rw [hsettle] at hworld
      cases ht : top.result with
      | halt | revert =>
        simp only [TopLevel.Run.settlement, hn, ht]
        rw [ht] at hworld
        exact ⟨hworld, Std.HashSet.not_mem_emptyWithCapacity⟩
      | success out gas meter world sub trail =>
        simp only [TopLevel.Run.settlement, hn, ht]
        change root.outcome >>= settle root.frame = _ at hsettle
        rw [ht] at hsettle
        obtain ⟨e, he, hs⟩ := Except.bind_eq_ok hsettle
        rw [ht] at hworld
        exact ⟨hworld, fun ha => hraw e he (settle_success_deletions hnc hs ▸ ha)⟩

end Blanc.Chain
