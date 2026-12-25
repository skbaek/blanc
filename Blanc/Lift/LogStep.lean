import Blanc.Chain.CodeHistoryRoute
import Blanc.Chain.StaticCallLogs
import Blanc.Lift.ClaimReturn
import Blanc.Lift.ReturnDataStep
import Blanc.Lift.SpineEnds

/-! # The logs along a spine walk

Contract-neutral. `LOG n` appends one entry to `substate.logs`, and no other quiet step changes
them. This file carries the log list along a walk, so a theorem about a finished frame can say
exactly which events it emitted:

* `logs_of_quiet`: a quiet step other than a `LOG` keeps the logs, `SSTORE` included.
* `logs_of_staticcall_next`: a `STATICCALL` keeps the logs, whatever the callee does.
* `step_log_logs`: the entry a `LOG n` appends.
* `WithLogs L R`: `R`, given that the logs are `L`. It is a `LoglessStep` and a `SpineCut`, so
  every contract-neutral `cpsPre_*` lemma and `step_spine` carry it; `cpsPre_log_entry` passes a
  `LOG n` and appends its entry to `L`; `WithLogs.staticcall` passes a `STATICCALL`; `WithLogs.pass` passes any
  other step, such as an `SSTORE`.
* `Ends.returned`: a `RETURN` keeps the world and the substate (`HaltOp.run_return_state`), so the
  finished frame's logs are the ones the walk carried to it. `Ends.stopped` is the same for a `STOP`.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A plain family's successful step keeps the logs, unless it is a `LOG`. -/
theorem Family.step_logs {f : Family} {x : Frame.Running} {s' : Frame.State}
    (noLog : ∀ row, f ≠ .log row) (h : f.step x = .ok s') :
    s'.substate.logs = x.state.substate.logs := by
  cases f with
  | word _ => obtain ⟨_, _, rfl⟩ := liftMachine_ok h; rfl
  | shuffle _ => obtain ⟨_, _, rfl⟩ := liftMachine_ok h; rfl
  | memory _ => obtain ⟨_, _, rfl⟩ := liftMachine_ok h; rfl
  | log row => exact absurd rfl (noLog row)
  | read _ =>
    simp only [Family.step, Frame.State.liftRead] at h
    split at h
    · cases h
    · cases h
      exact (Frame.State.applyReadTouch_keeps _ _ _).2.2.1
  | store kind =>
    cases kind <;>
      (simp only [Family.step, Frame.State.liftStore] at h
       split at h
       · cases h
       · cases h
         exact Frame.State.applyStoreTouch_logs _ _ _ _)

/-- A successful jump keeps the logs. -/
theorem JumpOp.step_logs {r r' : Frame.Running} {j : JumpOp} (h : JumpOp.step r j = .ok r') :
    r'.state.substate.logs = r.state.substate.logs := by
  cases j with
  | jumpdest => exact (jumpdest_run h).2.2.substate.logs.symm
  | jump =>
    rcases hs : r.state.stack with _ | ⟨d, rest⟩
    · have hs' : r.state.machine.stack = [] := hs
      simp only [JumpOp.step, JumpOp.stepCore, Frame.State.pop, Frame.State.liftMachineValue,
        Machine.pop, hs', bind, Except.bind] at h
      cases h
    · exact (jump_run hs h).2.2.substate.logs.symm
  | jumpi =>
    rcases hs : r.state.stack with _ | ⟨d, _ | ⟨w, rest⟩⟩
    · have hs' : r.state.machine.stack = [] := hs
      simp only [JumpOp.step, JumpOp.stepCore, Frame.State.pop, Frame.State.liftMachineValue,
        Machine.pop, hs', bind, Except.bind] at h
      cases h
    · have hs' : r.state.machine.stack = [d] := hs
      simp only [JumpOp.step, JumpOp.stepCore, Frame.State.pop, Frame.State.liftMachineValue,
        Machine.pop, hs', Frame.State.withMachine, bind, Except.bind] at h
      cases h
    · exact (jumpi_run hs h).2.2.substate.logs.symm

/-- **Every quiet step of a spine but a `LOG` keeps the logs**: a node whose operation is neither
a message operation, a halt nor a `LOG` hands its successor the same `substate.logs`. -/
theorem logs_of_quiet {nd nx : Frame.Run.Node} {op : Op} (hop : nd.start.getOp = some op)
    (quiet : OpQuiet (some op) = true) (noLog : ∀ n, op ≠ .next (.plain (.log n)))
    (next : nd.parentNext = some nx) :
    nx.start.state.substate.logs = nd.start.state.substate.logs := by
  have hop' : nd.start.context.code.getOp nd.start.pc = some op := hop
  cases op with
  | halt l => cases quiet
  | jump j =>
    obtain ⟨r', hj, -, hst⟩ := parentNext_jumpOp hop' next
    rw [← hst]
    exact JumpOp.step_logs hj
  | next n =>
    have hn : ∀ x, n ≠ .message x := by
      intro x h
      subst h
      cases quiet
    cases (parentNext_nextOp hop' next).1 with
    | next pc h =>
      obtain ⟨f, hf, heq⟩ := NextOp.step_family hn ⟨pc, nd.start.context, nd.start.state⟩
      rw [heq] at h
      refine Family.step_logs (x := ⟨pc, nd.start.context, nd.start.state⟩) (fun row hrow => ?_)
        (ofHalt_next h).1
      subst hrow
      cases n with
      | plain op =>
        obtain ⟨n, rfl⟩ := (PlainOp.logRow?_isSome_iff op).1
          (by rw [PlainOp.logRow?_eq_some.2 (Option.some.inj hf)]; rfl)
        exact noLog n rfl
      | message x => exact hn x rfl
      | push _ _ | dupn _ | swapn _ | exchange _ => cases hf
    | callDone pc hs =>
      obtain ⟨f, -, heq⟩ := NextOp.step_family hn ⟨pc, nd.start.context, nd.start.state⟩
      rw [heq] at hs; exact absurd hs ofHalt_ne_spawn
    | callRan pc hs =>
      obtain ⟨f, -, heq⟩ := NextOp.step_family hn ⟨pc, nd.start.context, nd.start.state⟩
      rw [heq] at hs; exact absurd hs ofHalt_ne_spawn

/-- **A `STATICCALL` keeps the caller's logs**, whatever code the callee runs and however the call
ends: no premise on the callee. `staticCallNode_effects` gives the stack, memory and world. -/
theorem logs_of_staticcall_next {nd nx : Frame.Run.Node}
    (hop : nd.start.getOp = some (.next (.message .staticcall)))
    (rules : nd.start.context.block.rules.stateGas = none) (next : nd.parentNext = some nx) :
    nx.start.state.substate.logs = nd.start.state.substate.logs := by
  rcases nd with ⟨r, e, t⟩
  change r.getOp = _ at hop
  have static {child : Frame} {p pc} (hs : step r = .ok (.spawn child p pc)) :
      child.message.context.isStatic = true := by
    obtain ⟨_, eq, spawn⟩ := spawn_opcode hs
    rw [hop] at eq
    cases eq
    obtain ⟨_, _, _, _, _, _, _, args⟩ := staticcall_spawn_stack rules spawn
    exact staticcall_spawn_static args rules spawn
  cases t with
  | next hs =>
    cases Option.some.inj next
    rcases step_records rules hs with same | ⟨-, ⟨⟨_, _, eq, -⟩, -⟩ | ⟨eq, -⟩⟩
    · exact same.logs
    · rw [hop] at eq; cases eq
    · rw [hop] at eq; cases eq
  | callDone hs he hr =>
    cases Option.some.inj next
    exact static_call_logs hs (static hs) rules (.inl he) hr
  | callRan hs he run hr =>
    cases Option.some.inj next
    exact static_call_logs hs (static hs) rules (.inr ⟨_, _, ⟨run⟩, he, rfl⟩) hr
  | halt | callDoneEnd | callRanEnd => cases next

/-- **`LOG n` appends one entry**: the frame's address, the topics, and the named slice of memory. -/
theorem step_log_logs {ctx : CallContext} {s s' : Frame.State} {n : Fin 5} {off sz : U256}
    {topics rest : List U256} (hs : s.stack = off :: sz :: topics ++ rest)
    (hlen : topics.length = n.val) (run : NextOp.Run ctx s (.plain (.log n)) s') :
    s'.substate.logs = s.substate.logs ++
      [⟨ctx.recipient, topics, (s.memory.read off.toNat sz.toNat).1⟩] := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step, Frame.State.liftLog] at h
  split at h
  · cases h
  · rename_i m log hm
    cases h
    obtain ⟨-, off', sz', topics', rest', hs', hlen', -, rfl, -⟩ := LogRow.step_ok hm
    change s.stack = off' :: sz' :: topics' ++ rest' at hs'
    rw [hs] at hs'
    obtain ⟨rfl, hst⟩ := List.cons.inj hs'
    obtain ⟨rfl, htr⟩ := List.cons.inj hst
    obtain ⟨rfl, -⟩ := List.append_inj htr (by rw [hlen, hlen'])
    rfl

/-! ### Carrying the logs along a walk -/

/-- **A walk that knows the logs**: if the logs at `nd` are `L`, `R` holds at `nd`. When `R` names the
walk's first node (`Ends F`), state the walk for an arbitrary node, as `Blanc/Lift/LiftControls.lean`
does: from `F` itself, `step_spine` takes `R` to vary with the node. -/
def WithLogs (L : List Log) (R : Frame.Run.Node → Option Frame.Run.Node → Prop)
    (nd : Frame.Run.Node) (endN : Option Frame.Run.Node) : Prop :=
  nd.start.state.substate.logs = L → R nd endN

section

variable {L : List Log} {R : Frame.Run.Node → Option Frame.Run.Node → Prop}
  {nd nx : Frame.Run.Node} {endN : Option Frame.Run.Node}

/-- Pass a quiet step that is not a `LOG`, given how `R` passes it. `SpineStep` leaves `SSTORE`
to the walk's own lemma; this carries the logs over it. -/
theorem WithLogs.pass {op : Op} (hop : nd.start.getOp = some op) (quiet : OpQuiet (some op) = true)
    (noLog : ∀ n, op ≠ .next (.plain (.log n))) (next : nd.parentNext = some nx)
    (step : R nx endN → R nd endN) (k : WithLogs L R nx endN) : WithLogs L R nd endN :=
  fun hl => step (k ((logs_of_quiet hop quiet noLog next).trans hl))

/-- Pass a `STATICCALL`, given how `R` passes it. -/
theorem WithLogs.staticcall (hop : nd.start.getOp = some (.next (.message .staticcall)))
    (rules : nd.start.context.block.rules.stateGas = none) (next : nd.parentNext = some nx)
    (step : R nx endN → R nd endN) (k : WithLogs L R nx endN) : WithLogs L R nd endN :=
  fun hl => step (k ((logs_of_staticcall_next hop rules next).trans hl))

instance [walk : LoglessStep R] : LoglessStep (WithLogs L R) where
  step hop quiet noStore noLog next k :=
    WithLogs.pass hop quiet noLog next (walk.step hop quiet noStore noLog next) k

instance [cutR : SpineCut R] : SpineCut (WithLogs L R) where
  cut hop quiet noStore last := fun _ => cutR.cut hop quiet noStore last

variable [walk : SpineStep R] [cutR : SpineCut R] {c : Cert} {f : SFunc} {ctx : CallContext}
  {mem : Memory} {W : World}

/-- **`LOG n` with the logs known**: the walk goes on with the new entry at their end. -/
theorem cpsPre_log_entry {n : Fin 5} {off sz : U256} {topics rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain (.log n)) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = off :: sz :: topics ++ rest) (hlen : topics.length = n.val)
    (hmem : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      WithLogs (L ++ [⟨ctx.recipient, topics, (mem.read off.toNat sz.toNat).1⟩]) R nx endN) :
    WithLogs L R nd endN := by
  intro hl
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_log hst hlen hrun
    have hl' := step_log_logs hst hlen hrun
    rw [hl, hctx, Memory.read_eq_of_agreeOn (hmem.agreeOn _ _)] at hl'
    exact walk.step hop rfl (by intro h; cases h) hpn (k _ hs' ((parentNext_context hpn).1.trans hctx)
      hst' (fun j => (hmem' j).trans (hmem j)) (hw'.trans hw) hl')

end

/-! ### The logs of a finished frame -/

/-- **A `RETURN` in `Ends`**: the frame finishes with the named slice of memory, the world of the
walk, and the substate, logs included, of the returning node. -/
theorem Ends.returned {F x : Frame.Run.Node} {Q : Prop} {c : Cert} {e : Option Frame.Run.Node}
    {oi os : U256} {rest : List U256} {mem : Memory} {W : World}
    (hs : SFunc.RunPrefix c x (.last .return_) e) (hst : x.start.state.stack = oi :: os :: rest)
    (hm : x.start.state.memory.ByteEq mem) (hw : x.start.state.world = W)
    (k : ∀ st, F.exit = .ok (.finished (mem.read oi.toNat os.toNat).1 st) → st.world = W →
      st.substate = x.start.state.substate → Q) : Ends F Q x e := fun loc fin => by
  obtain ⟨n, hn, hf⟩ := finish_mem_of_suffix loc fin
  have claim : BinaryDispatch.LocatedClaim F Q x e :=
    BinaryDispatch.LocatedClaim.returned hs fun data st hexit hstep => by
      obtain ⟨rfl, hw', hsub⟩ := HaltOp.run_return_state hst hstep
      rw [Memory.read_eq_of_agreeOn (hm.agreeOn _ _)] at hexit
      exact k st hexit (hw'.trans hw) hsub
  exact (claim (fun _ h => by cases Option.some.inj h; exact loc) n hn).1 hf

/-- **A `STOP` in `Ends`**: the frame finishes with no output, in the state of the stopping node:
its world and its substate, logs included. -/
theorem Ends.stopped {F x : Frame.Run.Node} {Q : Prop} {c : Cert} {e : Option Frame.Run.Node}
    (hs : SFunc.RunPrefix c x (.last .stop) e)
    (k : F.exit = .ok (.finished [] x.start.state) → Q) : Ends F Q x e := fun loc _ =>
  k ((CallView.spine_exit_eq (F := F) (loc.subset (spine_self_mem x))).symm.trans (exit_of_halt hs))

end Blanc.Lift
