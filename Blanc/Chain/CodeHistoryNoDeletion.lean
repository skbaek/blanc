import Blanc.Chain.CodeHistorySchedule

/-! Pending deletions through nested execution, precompiles, and frame settlement. A precompile and
a settlement keep the whole substate but for the touched accounts, so the logs too. -/

namespace Blanc.Chain

open Jaune

private theorem chargeGas_substate {s t : Frame.State} {gas : Nat}
    (h : s.chargeGas gas = .ok t) : t.substate = s.substate := by
  unfold Frame.State.chargeGas Frame.State.liftMachine at h
  split at h <;> cases h
  rfl

private theorem chargeDeposit_substate {rules : ForkRules} {code : Bytes} {s t : Frame.State}
    (hn : rules.stateGas = none) (h : chargeDeposit rules code s = .ok t) :
    t.substate = s.substate := by
  simp only [chargeDeposit, hn] at h
  have chargeThenSize
      (hh : (do
        let u ← s.chargeGas (code.length * Gas.codeDeposit)
        if rules.code.maxCodeSize < code.length then .error (.outOfGas .none, u) else .ok u) = .ok t) :
      t.substate = s.substate := by
    obtain ⟨u, hu, hh⟩ := Except.bind_eq_ok hh
    split at hh <;> cases hh
    exact chargeGas_substate hu
  split at h
  · split at h
    · cases h
    · exact chargeThenSize h
  · exact chargeThenSize h

/-- A successful settlement carries the raw exit's substate, touching the frame's own account,
including when it deposits code. -/
theorem settle_success_substate {f : Frame} {e : Frame.Exit} {out gas meter world sub trail}
    (hn : f.message.context.block.rules.stateGas = none)
    (h : settle f e = .ok (.success out gas meter world sub trail)) :
    sub = (e.state.recordTouch f.message.context.block.rules true
      f.message.context.recipient).substate := by
  cases e with
  | halted | reverted => simp only [settle] at h; cases h
  | finished bytes s =>
    simp only [settle] at h
    split at h
    · cases h
      rfl
    · split at h
      · rename_i _ t hd
        unfold depositCode at hd
        generalize hh : chargeDeposit f.message.context.block.rules bytes
          (s.recordTouch f.message.context.block.rules true f.message.context.recipient) = x at hd
        cases x with
        | error => cases hd
        | ok u =>
          cases hd
          cases h
          have kept := chargeDeposit_substate hn hh
          exact kept
      · cases h

/-- A successful settlement carries the raw exit's deletion set. -/
theorem settle_success_deletions {f : Frame} {e : Frame.Exit} {out gas meter world sub trail}
    (hn : f.message.context.block.rules.stateGas = none)
    (h : settle f e = .ok (.success out gas meter world sub trail)) :
    sub.selfDestructs = e.state.selfDestructs := by
  rw [settle_success_substate hn h]
  unfold Frame.State.recordTouch
  split <;> rfl

/-- A successful settlement carries the raw exit's logs. -/
theorem settle_success_logs {f : Frame} {e : Frame.Exit} {out gas meter world sub trail}
    (hn : f.message.context.block.rules.stateGas = none)
    (h : settle f e = .ok (.success out gas meter world sub trail)) :
    sub.logs = e.state.substate.logs := by
  rw [settle_success_substate hn h]
  unfold Frame.State.recordTouch
  split <;> rfl

/-- A precompile only updates its entry state's machine on the exit channels. -/
theorem precompile_world_substate {r : Frame.Running} {tar : Address} {e : Frame.Exit}
    (h : runPrecompile r tar = .ok e) :
    e.state.world = r.state.world ∧ e.state.substate = r.state.substate := by
  unfold runPrecompile Frame.Exit.ofPrecompileResult at h
  split at h
  · cases h
    exact ⟨rfl, rfl⟩
  · split at h <;> cases h <;> exact ⟨rfl, rfl⟩

/-- A frame that succeeds at entry ran a precompile: it settles an exit with the starting
substate. -/
theorem enterWith_done_success {f : Frame} {s : Frame.State} {out gas meter world sub trail}
    (h : enterWith f s = .done (.ok (.success out gas meter world sub trail))) :
    ∃ e, settle f e = .ok (.success out gas meter world sub trail) ∧
      e.state.substate = s.substate := by
  unfold enterWith at h
  rcases ht : f.message.transfer f.enteredWorld with fault | entered <;> simp only [ht] at h
  · cases h
  · rcases ha : f.message.codeAddress with _ | address <;> simp only [ha] at h
    · cases h
    · split at h
      · injection h with hr
        obtain ⟨e, he, hsettle⟩ := Except.bind_eq_ok hr
        exact ⟨e, hsettle, (precompile_world_substate he).2⟩
      · cases h

/-- A precompile that succeeds at entry carries the starting deletion set. -/
theorem enterWith_done_success_deletions {f : Frame} {s : Frame.State} {out gas meter world sub trail}
    (hn : f.message.context.block.rules.stateGas = none)
    (h : enterWith f s = .done (.ok (.success out gas meter world sub trail))) :
    sub.selfDestructs = s.selfDestructs := by
  obtain ⟨e, hsettle, same⟩ := enterWith_done_success h
  exact (settle_success_deletions hn hsettle).trans (congrArg Substate.selfDestructs same)

/-- A frame's start state records no self-destruct its checkpoint does not. -/
theorem start_noDeletion {f : Frame} {a : Address}
    (h : a ∉ f.checkpoint.selfDestructs) : a ∉ f.startState.selfDestructs := by
  unfold Frame.startState
  dsimp only
  split
  · exact Std.HashSet.not_mem_emptyWithCapacity
  · exact h

private theorem resumeCaller_exit_noDeletion {rules : ForkRules} {f : Frame} {p : Pending}
    {res : Except Fault Frame.Result} {e : Frame.Exit} {a : Address}
    (h : resumeCaller rules f p res = .error (.ok e)) (hc : a ∉ f.checkpoint.selfDestructs)
    (hres : ∀ out gas meter w sub trail, res = .ok (.success out gas meter w sub trail) →
      a ∉ sub.selfDestructs) : a ∉ e.state.selfDestructs := by
  unfold resumeCaller at h
  split at h
  · cases h
  · rename_i result
    split at h
    · cases h
    · rename_i reason s hr
      have hn : s.selfDestructs = _ := (resume_records hr).1
      cases h
      change a ∉ s.selfDestructs
      rw [hn]
      cases result with
      | success out gas meter w sub trail =>
        intro ha
        exact (Std.HashSet.mem_union_iff.mp ha).elim hc (hres _ _ _ _ _ _ rfl)
      | revert | halt => exact hc
    · cases h

/-- Every raw exit of a run keeps the address off the deletion list, provided no visit at that
storage recipient executed `SELFDESTRUCT`. This quantifies over rolled-back visits too. -/
theorem frame_raw_noDeletion {a : Address} {r : Frame.Running}
    {out : Except Fault Frame.Exit} (t : Frame.Run r (.exit out))
    (hn : r.context.block.rules.stateGas = none) (hs : a ∉ r.state.selfDestructs)
    (path : List Nat) (kept start : Bool) (enc : List CallContext) (counter : Nat)
    (safe : ∀ v, Frame.Run.Event.visit v ∈ Frame.Run.eventsFrom t path kept start enc counter →
      v.node.start.context.recipient = a → v.node.start.getOp ≠ some (.halt .selfdestruct)) :
    ∀ e, out = .ok e → a ∉ e.state.selfDestructs := by
  cases t with
  | halt hstep =>
    intro e he
    cases he
    exact step_noDeletion hn hs
      (safe _ (by rw [Frame.Run.eventsFrom]; exact List.mem_singleton_self _)) hstep
  | next hstep rest =>
    have hhead := safe _ (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_self)
    exact frame_raw_noDeletion rest hn (step_noDeletion hn hs hhead hstep) path kept false enc counter
      (fun v hv => safe v (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hv))
  | callDone hstep he hres rest =>
    have hhead := safe _ (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_self)
    have hck := step_noDeletion hn hs hhead hstep
    have hn' := step_spawn_block hstep
    have hnext := resumeCaller_noDelete hres hck (fun _ _ _ _ _ _ hh => by
      rw [hh] at he
      have hdel := enterWith_done_success_deletions
        (by rw [hn']; exact hn) he
      exact fun h => start_noDeletion hck (hdel ▸ h))
    exact frame_raw_noDeletion rest hn hnext path kept false enc (counter + 1)
      (fun v hv => safe v (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_of_mem _ hv))
  | @callRan _ f _ _ cr raw _ _ hstep he child hres rest =>
    have hhead := safe _ (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_self)
    have hck := step_noDeletion hn hs hhead hstep
    have hn' := (step_spawn_enter_context hstep he).1
    have hraw := frame_raw_noDeletion child (hn' ▸ hn) (enter_noDelete hck he)
      (path ++ [counter]) (kept && Frame.settlementCommits f raw) true (r.context :: enc) 0
      (fun v hv => safe v (by
        rw [Frame.Run.eventsFrom]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)))
    have hnext := resumeCaller_noDelete hres hck (fun _ _ _ _ _ _ hh => by
      obtain ⟨e, he', hsettle⟩ := Except.bind_eq_ok hh
      rw [settle_success_deletions (by rw [step_spawn_block hstep]; exact hn) hsettle]
      exact hraw e he')
    exact frame_raw_noDeletion rest hn hnext path kept false enc (counter + 1)
      (fun v hv => safe v (by
        rw [Frame.Run.eventsFrom]
        exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hv))))
  | callDoneEnd hstep he hres =>
    have hhead := safe _ (by rw [Frame.Run.eventsFrom]; exact List.mem_singleton_self _)
    have hck := step_noDeletion hn hs hhead hstep
    intro e hout
    rw [hout] at hres
    exact resumeCaller_exit_noDeletion hres hck (fun _ _ _ _ _ _ hh => by
      rw [hh] at he
      rw [enterWith_done_success_deletions (by rw [step_spawn_block hstep]; exact hn) he]
      exact start_noDeletion hck)
  | @callRanEnd _ f _ _ cr raw _ hstep he child hres =>
    have hhead := safe _ (by rw [Frame.Run.eventsFrom]; exact List.mem_cons_self)
    have hck := step_noDeletion hn hs hhead hstep
    have hn' := (step_spawn_enter_context hstep he).1
    have hraw := frame_raw_noDeletion child (hn' ▸ hn) (enter_noDelete hck he)
      (path ++ [counter]) false true (r.context :: enc) 0
      (fun v hv => safe v (by
        rw [Frame.Run.eventsFrom]
        exact List.mem_cons_of_mem _ (List.mem_append_left _ hv)))
    intro e hout
    rw [hout] at hres
    exact resumeCaller_exit_noDeletion hres hck (fun _ _ _ _ _ _ hh => by
      obtain ⟨e, he', hsettle⟩ := Except.bind_eq_ok hh
      rw [settle_success_deletions (by rw [step_spawn_block hstep]; exact hn) hsettle]
      exact hraw e he')
termination_by sizeOf t

end Blanc.Chain
