import Blanc.Chain.RecipientsFacts

/-! Transient storage across a message instruction whose continuation needs no child run. -/

namespace Blanc.Chain

open Jaune

/-- A message instruction that returns directly preserves the transient store. -/
theorem step_message_next_transient {r : Frame.Running} {op : MessageOp} {pc : Nat}
    {s : Frame.State} (hop : r.context.code.getOp r.pc = some (.next (.message op)))
    (hs : step r = .ok (.next pc s)) : s.world.transientStorage = r.state.world.transientStorage := by
  have hstep : StepWK (fun _ τ => τ = r.state.world.transientStorage) (NextOp.step r (.message op)) :=
    MessageOp.Outcome.toStep_wk
      (MessageOp.step_wkg r.context ⟨fun _ _ _ h _ => h⟩ r.state rfl op)
  rw [Except.ok.inj ((step_of_next hop).symm.trans hs)] at hstep
  exact hstep

private theorem resume_done_transient {r : Frame.Running} {f : Frame} {pending : Pending} {pc : Nat}
    {res : Except Fault Frame.Result} {s : Frame.State}
    (hs : step r = .ok (.spawn f pending pc)) (he : enter f = .done res)
    (hr : resumeCaller r.context.block.rules f pending res = .ok s) :
    s.world.transientStorage = r.state.world.transientStorage := by
  obtain ⟨result, rfl, hw⟩ := resumeCaller_ok_world hr
  have hcheckpoint := (spawn_checkpoint_accounts hs).1
  rw [hw]
  cases result with
  | revert | halt => exact hcheckpoint
  | success out gas meters world sub trail =>
    have hcall : f.message.kind = .call := by
      cases hk : f.message.kind with
      | call => rfl
      | create =>
        have hnone := (step_spawn_kindCoherent hs).mp hk
        unfold enter enterWith at he
        simp only [hnone] at he
        split at he <;> cases he
    have htransfer := (enter_call_world hcall).2 out gas meters world sub trail he
    exact (transfer_protectedKept htransfer).1.trans hcheckpoint

/-- A message instruction that advanced without opening a child preserves transient storage. -/
theorem parentNext_message_next_transient {n n' : Frame.Run.Node} {op : MessageOp} {pc : Nat}
    {s : Frame.State} (hop : n.start.context.code.getOp n.start.pc = some (.next (.message op)))
    (hh : n.head = .next pc s) (hn : n.parentNext = some n') :
    n'.start.state.world.transientStorage = n.start.state.world.transientStorage := by
  rcases n with ⟨r, out, run⟩
  cases run <;> simp only [Frame.Run.Node.head, reduceCtorEq] at hh
  rename_i hs rest
  simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
  subst n'
  exact step_message_next_transient hop hs

/-- A child that finished at entry leaves transient storage unchanged on the caller's continuation. -/
theorem parentNext_callDone_transient {n n' : Frame.Run.Node} {f : Frame}
    {res : Except Fault Frame.Result} {pc : Nat} {s : Frame.State}
    (hh : n.head = .callDone f res pc s) (hn : n.parentNext = some n') :
    n'.start.state.world.transientStorage = n.start.state.world.transientStorage := by
  rcases n with ⟨r, out, run⟩
  cases run <;> simp only [Frame.Run.Node.head, reduceCtorEq] at hh
  rename_i he hs hr rest
  simp only [Frame.Run.Node.parentNext, Option.some.injEq] at hn
  subst n'
  exact resume_done_transient hs he hr

end Blanc.Chain
