import Blanc.Chain.EtherHistoryCalls
import Blanc.Chain.EtherHistoryTerminal

/-! Account balances in the native witnesses of frame adjacency. -/

namespace Blanc.Chain

open Jaune

private theorem spawn_checkpoint_balance {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (h : step r = .ok (.spawn f p pc)) (a : Address) :
    bal f.checkpoint.world.state a = bal r.state.world.state a := by
  obtain ⟨op, hget, _⟩ := spawn_opcode h
  exact congrArg U256.toNat (step_balance a r (.spawn f p pc) h (by rw [hget]; intro hc; cases hc))

private theorem spawn_entered_bound {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (h : step r = .ok (.spawn f p pc)) (hB : totalEther r.state.world.state < 2 ^ 256) :
    totalEther f.enteredWorld.state < 2 ^ 256 := by
  rw [totalEther_enteredWorld]
  have hcp : totalEther f.checkpoint.world.state ≤ totalEther r.state.world.state :=
    step_fle (le_refl (totalEther r.state.world.state)) hB h
  exact lt_of_le_of_lt hcp hB

/-- A plain next step changes no account balance. -/
theorem next_node_balance {n : Frame.Run.Node} {pc : Nat} {s : Frame.State}
    (h : n.head = .next pc s) (a : Address) :
    bal s.world.state a = bal n.start.state.world.state a := by
  rcases n with ⟨r, out, t⟩
  cases t <;> unfold Frame.Run.Node.head at h <;> dsimp only at h <;> cases h
  rename_i hs rest
  have hsafe : r.getOp ≠ some (.halt .selfdestruct) := by
    intro hget
    rw [step_of_halt hget] at hs
    cases hhalt : HaltOp.step r.context r.state .selfdestruct <;> rw [hhalt] at hs <;> cases hs
  exact congrArg U256.toNat (step_balance a r _ hs hsafe)

/-- A recorded nested entry comes from a native spawning step and an actual entered running state. -/
theorem callRan_entry_native {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {o : Except Fault Frame.Exit} {pc : Nat} {s : Frame.State}
    (h : n.head = .callRan f cr o pc s) :
    ∃ p, step n.start = .ok (.spawn f p pc) ∧ enter f = .run cr := by
  rcases n with ⟨r, out, t⟩
  cases t <;> unfold Frame.Run.Node.head at h <;> dsimp only at h <;> cases h
  rename_i he child hs hres rest
  exact ⟨_, hs, he⟩

/-- At a nested entry a manager recipient gets the recorded slack. A forwarding
DELEGATECALL can carry inherited value only within its parent's storage context. -/
theorem spawn_entry_balance_ledger {r cr : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    {a : Address} (hs : step r = .ok (.spawn f p pc)) (he : enter f = .run cr)
    (hn : r.context.block.rules.stateGas = none) (hB : totalEther r.state.world.state < 2 ^ 256)
    (hdelegate : r.context.recipient = a → r.getOp ≠ some (.next (.message .delegatecall))) :
    bal r.state.world.state a + (if cr.context.recipient = a then cr.context.value.toNat else 0) =
      bal cr.state.world.state a + (if r.context.recipient = a then messageEther f.message else 0) := by
  obtain ⟨op, hop, hroute⟩ := step_spawn_etherRoute hs hn
  have hi := transfer_balance_ledger (a := a) (enter_world (.inl ⟨cr, he, rfl⟩))
    (spawn_entered_bound hs hB)
  have hbal := congrArg U256.toNat (enteredWorld_balance a f)
  change bal f.enteredWorld.state a = bal f.checkpoint.world.state a at hbal
  rw [hbal, spawn_checkpoint_balance hs a] at hi
  have hctx := Frame.enter_run_context he
  rw [hctx]
  have hout : (if f.message.context.caller = a then messageEther f.message else 0) =
      (if r.context.recipient = a then messageEther f.message else 0) := by
    cases ht : f.message.transfersValue
    · simp only [messageEther, ht, ↓reduceIte, Bool.false_eq_true, ite_self]
    · rw [hroute.1 ht]
  have hin : (if f.message.context.recipient = a then messageEther f.message else 0) =
      (if f.message.context.recipient = a then f.message.context.value.toNat else 0) := by
    by_cases hrec : f.message.context.recipient = a
    · rw [ite_eq_left hrec, ite_eq_left hrec]
      cases ht : f.message.transfersValue
      · rcases hroute.2 ht with hv | ⟨hd, hr⟩
        · simp only [messageEther, ht, hv, Bool.false_eq_true, ↓reduceIte]
          rfl
        · exact (hdelegate (hr.symm.trans hrec) (hd ▸ hop)).elim
      · rw [messageEther, ite_eq_left ht]
    · rw [ite_eq_right hrec, ite_eq_right hrec]
  rwa [hout, hin] at hi

private theorem entryDone_kind {f : Frame} {res : Frame.Result}
    (hc : f.message.KindCoherent) (he : enter f = .done (.ok res)) : f.message.kind = .call := by
  cases hk : f.message.kind
  · rfl
  · have ha := hc.mp hk
    unfold enter enterWith at he
    simp only [ha] at he
    split at he <;> cases he

private theorem callDone_balance_mono_native {r : Frame.Running} {f : Frame} {p : Pending}
    {pc : Nat} {s : Frame.State} {res : Except Fault Frame.Result}
    (hs : step r = .ok (.spawn f p pc)) (he : enter f = .done res)
    (hr : resumeCaller r.context.block.rules f p res = .ok s)
    (hn : r.context.block.rules.stateGas = none) (hB : totalEther r.state.world.state < 2 ^ 256)
    {a : Address} (hparent : r.context.recipient ≠ a) :
    bal r.state.world.state a ≤ bal s.world.state a := by
  obtain ⟨result, hres, hw⟩ := resumeCaller_ok_world hr
  rw [hres] at he
  have hcp := spawn_checkpoint_balance hs a
  cases result with
  | halt | revert =>
    rw [hw]
    exact hcp.ge
  | success out gas meter w sub trail =>
    have hk := entryDone_kind (step_spawn_kindCoherent hs) he
    have ht := enter_world (.inr ⟨hk, out, gas, meter, sub, trail, he⟩)
    have hmono := transfer_balance_ledger (a := a) ht (spawn_entered_bound hs hB)
    have hbal := congrArg U256.toNat (enteredWorld_balance a f)
    change bal f.enteredWorld.state a = bal f.checkpoint.world.state a at hbal
    rw [hbal, hcp] at hmono
    obtain ⟨_, _, hroute⟩ := step_spawn_etherRoute hs hn
    have hzero : (if f.message.context.caller = a then messageEther f.message else 0) = 0 := by
      cases hp : f.message.transfersValue
      · simp only [messageEther, hp, Bool.false_eq_true, ↓reduceIte, ite_self]
      · rw [hroute.1 hp, ite_eq_right hparent]
    rw [hzero, Nat.add_zero] at hmono
    rw [hw]
    change bal r.state.world.state a ≤ bal w.state a
    rw [← hmono]
    exact Nat.le_add_right _ _

/-- An instant call from another account, continued in that frame, can only credit the
protected account. Failure resumes at the unspent checkpoint. -/
theorem callDone_balance_mono {n : Frame.Run.Node} {f : Frame} {res : Except Fault Frame.Result}
    {pc : Nat} {s : Frame.State} {a : Address} (h : n.head = .callDone f res pc s)
    (hn : n.start.context.block.rules.stateGas = none)
    (hB : totalEther n.start.state.world.state < 2 ^ 256) (hparent : n.start.context.recipient ≠ a) :
    bal n.start.state.world.state a ≤ bal s.world.state a := by
  rcases n with ⟨r, out, t⟩
  cases t <;> unfold Frame.Run.Node.head at h <;> dsimp only at h <;> cases h
  rename_i he hs hr rest
  exact callDone_balance_mono_native hs he hr hn hB hparent

/-- At a committing child return, the caller resumes with the balance in the native exit. -/
theorem callRan_return_balance {n : Frame.Run.Node} {f : Frame} {cr : Frame.Running}
    {e : Frame.Exit} {pc : Nat} {s : Frame.State}
    (h : n.head = .callRan f cr (.ok e) pc s)
    (hc : Frame.settlementCommits f (.ok e) = true) (a : Address) :
    bal s.world.state a = bal e.state.world.state a := by
  rcases n with ⟨r, out, t⟩
  cases t <;> unfold Frame.Run.Node.head at h <;> dsimp only at h <;> cases h
  rename_i hs he run hres rest
  obtain ⟨res, hr, hw⟩ := resumeCaller_ok_world hres
  obtain ⟨out, gas, m, w, sub, trail, hsettle⟩ := Frame.settlementCommits_iff.mp hc
  rw [hsettle] at hr
  cases hr
  rw [hw]
  exact settle_success_balance hsettle a

end Blanc.Chain
