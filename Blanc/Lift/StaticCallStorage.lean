import Blanc.Chain.CodeHistoryRoute
import Blanc.Chain.StaticSubtree
import Blanc.Lift.StaticStepStorage
import Blanc.Lift.SpinePred

/-! # Storage across one STATICCALL without a history premise

A direct STATICCALL transfers no value. If its child runs nonempty code,
the recipient has code, even when the caller has no code in the world.
This gives the strong static subtree invariant at the child independently
of the caller. These lemmas use the call boundary without state gas. -/

namespace Blanc.Lift

open Jaune Blanc.Chain

variable {r : Frame.Running} {child : Frame} {p : Pending} {pc : Nat}

/-- A static call cannot load nonempty code from an empty-code recipient. -/
theorem staticcall_start (hs : step r = .ok (.spawn child p pc))
    (hop : r.getOp = some (.next (.message .staticcall)))
    (legacy : r.context.block.rules.stateGas = none)
    (kind : child.message.kind = .call) (stat : child.message.context.isStatic = true)
    (same : child.checkpoint.world = r.state.world)
    {cr : Frame.Running} (enter : Jaune.enter child = .run cr) : StaticStart cr := by
  have ctx := Frame.enter_run_context enter
  refine ⟨by rw [ctx]; exact stat, ?_⟩
  rw [ctx]
  by_cases empty : (r.state.world.state.getCode child.message.context.recipient).size = 0
  · left
    have noDesignation : ¬ isValidDelegation (r.state.world.state.getCode child.message.context.recipient) := by
      intro valid
      exact (show (0 : Nat) ≠ eoaDelegatedCodeLength by decide) (empty.symm.trans valid.1)
    rw [spawn_call_code_at_recipient hs legacy rfl kind rfl noDesignation
      (fun _ eq => by rw [hop] at eq; cases eq) (fun _ eq => by rw [hop] at eq; cases eq)]
    exact empty
  · right
    apply (transfer_protectedKept ((enter_call_world kind).1 cr enter)).prot
    rw [same]
    exact protected_of_code empty

/-- The world the caller resumes in preserves all storage, on success,
reversion, or exceptional halt. -/
theorem staticcall_resume (hs : step r = .ok (.spawn child p pc))
    (hop : r.getOp = some (.next (.message .staticcall)))
    (legacy : r.context.block.rules.stateGas = none)
    {res : Except Fault Frame.Result} {s : Frame.State}
    (run : Jaune.enter child = .done res ∨
      ∃ cr raw, Nonempty (Frame.Run cr (.exit raw)) ∧ Jaune.enter child = .run cr ∧
        res = raw >>= Jaune.settle child)
    (resume : resumeCaller r.context.block.rules child p res = .ok s) :
    StorageKept r.state.world s.world := by
  obtain ⟨op, eq, spawn⟩ := spawn_opcode hs
  rw [hop] at eq
  cases eq
  obtain ⟨_, _, _, _, _, _, _, args⟩ := staticcall_spawn_stack legacy spawn
  obtain ⟨kind, stat, zero, _, _, _, same, _⟩ := message_step_spawn_eq_of_staticcall args legacy spawn
  obtain ⟨result, ok, world⟩ := resumeCaller_ok_world resume
  rw [world, ← same]
  cases result with
  | revert | halt => exact StorageKept.refl _
  | success out gas meter post sub trail =>
    change StorageKept _ post
    rcases run with done | ⟨cr, raw, ⟨t⟩, enter, result⟩
    · rw [ok] at done
      exact transfer_storageKept ((enter_call_world kind).2 _ _ _ _ _ _ done)
        (fun _ ne => (ne zero).elim)
    · rw [ok] at result
      obtain ⟨e, rawExit, settled⟩ := Except.bind_eq_ok result.symm
      rw [(settle_world settled).1 kind]
      exact (transfer_storageKept ((enter_call_world kind).1 cr enter)
        (fun _ ne => (ne zero).elim)).trans
          (static_run_storage cr raw t (staticcall_start hs hop legacy kind stat same enter) e rawExit)

/-- Every slot is stable across a STATICCALL step with a continuation,
including an immediate refusal with no child. -/
theorem storage_of_staticcall_next {n nx : Frame.Run.Node}
    (op : n.start.getOp = some (.next (.message .staticcall)))
    (legacy : n.start.context.block.rules.stateGas = none) (next : n.parentNext = some nx)
    (a : Address) (k : U256) :
    (nx.start.state.world.state.get a).storage.get k =
      (n.start.state.world.state.get a).storage.get k := by
  rcases n with ⟨r, e, t⟩
  change r.getOp = _ at op
  cases t with
  | next hs tail =>
    cases Option.some.inj next
    refine next_sload_eq (a := a) (k := k) (.inr ?_) hs ?_
    · intro m equal
      rw [op] at equal
      cases equal
      exact List.Mem.tail _ List.mem_cons_self
    · intro equal
      change r.getOp = _ at equal
      rw [op] at equal
      cases equal
  | callDone hs he hr tail =>
    cases Option.some.inj next
    exact congrArg (fun store : Storage => store.get k) ((staticcall_resume hs op legacy (.inl he) hr).2 a)
  | callRan hs he childRun hr tail =>
    cases Option.some.inj next
    exact congrArg (fun store : Storage => store.get k)
      ((staticcall_resume hs op legacy (.inr ⟨_, _, ⟨childRun⟩, he, rfl⟩) hr).2 a)
  | halt | callDoneEnd | callRanEnd => cases next

end Blanc.Lift
