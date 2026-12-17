import Blanc.Lift.SpineCall
import Blanc.Lift.SpinePrefix
import Blanc.Lift.SpinePrefixStep

/-! # The return-data buffer along a spine walk

Contract-neutral. A walk that reads a call's reply needs the caller's `machine.returnData` from
the `CALL` node to the instruction that reads it:

* `returnData_of_quiet`: every quiet step (neither a message operation nor a halt) keeps the
  buffer, from the per-family laws (`Family.step_returnData`, `JumpOp.step_returnData`,
  `NextOp.Run.returnData_eq`).
* `step_returndatacopy_within`, `returndatacopy_last`: a `RETURNDATACOPY` goes on only inside the
  buffer; out of bounds the node is the frame's last.
* `messageNode_resume`, `callNode_reply`: what a `CALL` node hands its successor: a refused call
  (no spawn, flag `0`), or the spawned child's result `r` with the buffer `r.output`, the output
  window holding its prefix, and flag `0` (failed child) or `1` (successful child).
* `WithReply out R`: `R`, given that the buffer is `out`; `SpineStep`, `LoglessStep` and `SpineCut` instances,
  and `cpsPre_returndatasize_reply`, `cpsPre_returndatacopy_reply` reading the buffer.
* `cpsPre_enterCall`: an internal helper entered, for any step-and-cut walk that ignores where the
  walk ends.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

/-- A plain family's successful step keeps the return-data buffer. -/
theorem Family.step_returnData {f : Family} {x : Frame.Running} {s' : Frame.State}
    (h : f.step x = .ok s') : s'.machine.returnData = x.state.machine.returnData := by
  cases f with
  | word row =>
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
    obtain ⟨_, _, _, _, _, _, _, _, hrd⟩ := WordRow.step_ok hm
    exact hrd
  | shuffle row =>
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := ShuffleRow.step_ok hm
    rfl
  | memory row =>
    obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
    obtain ⟨_, _, _, _, _, _, _, _, _, hrd⟩ := MemoryRow.step_ok hm
    exact hrd
  | log row =>
    simp only [Family.step, Frame.State.liftLog] at h
    split at h
    · cases h
    · rename_i m log hl
      cases h
      obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := LogRow.step_ok hl
      rfl
  | read row =>
    simp only [Family.step, Frame.State.liftRead] at h
    split at h
    · cases h
    · rename_i m t hr
      cases h
      obtain ⟨_, _, _, _, _, _, hrd, _⟩ := ReadRow.step_ok hr
      rw [(Frame.State.applyReadTouch_keeps _ _ _).1]
      exact hrd
  | store kind =>
    cases kind with
    | persistent =>
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m touch hs
        cases h
        obtain ⟨_, _, _, _, _, _, _, _, _, hrd, _⟩ := SstoreRow.step_ok hs
        rw [Frame.State.applyStoreTouch_machine]
        exact hrd
    | transient =>
      simp only [Family.step, Frame.State.liftStore] at h
      split at h
      · cases h
      · rename_i m touch hs
        cases h
        obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := TstoreRow.step_ok hs
        rw [Frame.State.applyStoreTouch_machine]
        rfl

/-- A successful jump keeps the return-data buffer. -/
theorem JumpOp.step_returnData {r r' : Frame.Running} {j : JumpOp} (h : JumpOp.step r j = .ok r') :
    r'.state.machine.returnData = r.state.machine.returnData := by
  cases j with
  | jumpdest => exact (jumpdest_run h).2.2.machine.returnData.symm
  | jump =>
    rcases hs : r.state.stack with _ | ⟨d, rest⟩
    · have hs' : r.state.machine.stack = [] := hs
      simp only [JumpOp.step, JumpOp.stepCore, Frame.State.pop, Frame.State.liftMachineValue,
        Machine.pop, hs', bind, Except.bind] at h
      cases h
    · exact (jump_run hs h).2.2.machine.returnData.symm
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
    · exact (jumpi_run hs h).2.2.machine.returnData.symm

/-- **A non-message instruction keeps the return-data buffer.** -/
theorem NextOp.Run.returnData_eq {ctx : CallContext} {s s' : Frame.State} {n : NextOp}
    (hn : ∀ x, n ≠ .message x) (run : NextOp.Run ctx s n s') :
    s'.machine.returnData = s.machine.returnData := by
  cases NodeRun.of_nextOpRun run with
  | next pc h =>
    obtain ⟨f, -, heq⟩ := NextOp.step_family hn ⟨pc, ctx, s⟩
    rw [heq] at h
    exact Family.step_returnData (ofHalt_next h).1
  | callDone pc hs =>
    obtain ⟨f, -, heq⟩ := NextOp.step_family hn ⟨pc, ctx, s⟩
    rw [heq] at hs; exact absurd hs ofHalt_ne_spawn
  | callRan pc hs =>
    obtain ⟨f, -, heq⟩ := NextOp.step_family hn ⟨pc, ctx, s⟩
    rw [heq] at hs; exact absurd hs ofHalt_ne_spawn

/-- **Every quiet step of a spine keeps the return-data buffer**: a node whose operation is
neither a message operation nor a halt hands its successor the same `machine.returnData`. This
is the step `SpineStep.step` passes over. -/
theorem returnData_of_quiet {nd nx : Frame.Run.Node} {op : Op} (hop : nd.start.getOp = some op)
    (quiet : OpQuiet (some op) = true) (next : nd.parentNext = some nx) :
    nx.start.state.machine.returnData = nd.start.state.machine.returnData := by
  have hop' : nd.start.context.code.getOp nd.start.pc = some op := hop
  cases op with
  | halt l => cases quiet
  | jump j =>
    obtain ⟨r', hj, -, hst⟩ := parentNext_jumpOp hop' next
    rw [← hst]
    exact JumpOp.step_returnData hj
  | next n =>
    have hn : ∀ x, n ≠ .message x := by
      intro x h
      subst h
      cases quiet
    exact NextOp.Run.returnData_eq hn (parentNext_nextOp hop' next).1.toNextOpRun

/-! ### `RETURNDATACOPY` -/

/-- A `RETURNDATACOPY` that goes on read inside the buffer. -/
theorem step_returndatacopy_within {ctx : CallContext} {s s' : Frame.State} {d o sz : U256}
    {rest : List U256} (hs : s.stack = d :: o :: sz :: rest)
    (run : NextOp.Run ctx s (.plain .returndatacopy) s') :
    o.toNat + sz.toNat ≤ s.machine.returnData.length := by
  obtain ⟨pc, h⟩ := nodeRun_plain (NodeRun.of_nextOpRun run)
  simp only [PlainOp.step, PlainOp.stepCore, PlainOp.family, Family.step] at h
  obtain ⟨m, hm, rfl⟩ := liftMachine_ok h
  obtain ⟨_, args, rest', pushed, hs', _, happ, _, _⟩ := MemoryRow.step_ok hm
  rcases args with ⟨a, b, c⟩
  change s.stack = a :: b :: c :: rest' at hs'
  rw [hs] at hs'
  obtain ⟨rfl, hbc⟩ := List.cons.inj hs'
  obtain ⟨rfl, hcr⟩ := List.cons.inj hbc
  obtain ⟨rfl, rfl⟩ := List.cons.inj hcr
  simp only [MemoryEffect.apply] at happ
  split at happ
  · cases happ
  · omega

/-- **An out-of-bounds `RETURNDATACOPY` ends the frame**: reading past the buffer is an
exceptional halt, so the node has no successor. -/
theorem returndatacopy_last {nd : Frame.Run.Node} {d o sz : U256} {rest : List U256}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.plain .returndatacopy)))
    (hst : nd.start.state.stack = d :: o :: sz :: rest)
    (oob : nd.start.state.machine.returnData.length < o.toNat + sz.toNat) : nd.parentNext = none := by
  rcases hpn : nd.parentNext with _ | nx
  · rfl
  · have within := step_returndatacopy_within hst (parentNext_nextOp hop hpn).1.toNextOpRun
    omega

/-! ### What a `CALL` node hands its successor -/

/-- **The successor of a message node**: the operation finished without a child (and the node
spawns nothing), or the node spawned a child and the caller resumed from that child's result. -/
theorem messageNode_resume {kind : MessageOp} {nd nx : Frame.Run.Node}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message kind)))
    (hn : nd.parentNext = some nx) :
    (nodeSpawn nd = none ∧
      MessageOp.step nd.start.context nd.start.state kind = .done (.ok nx.start.state)) ∨
    ∃ sp p, nodeSpawn nd = some sp ∧
      MessageOp.step nd.start.context nd.start.state kind = .spawn sp.child p ∧
      resumeCaller nd.start.context.block.rules sp.child p sp.result = .ok nx.start.state := by
  have inst := step_of_next hop
  rcases nd with ⟨r, out, run⟩
  cases run <;> simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hn
  all_goals obtain ⟨rfl⟩ := Option.some.inj hn
  case next h _ =>
    have hstep := Except.ok.inj (inst.symm.trans h)
    dsimp only [NextOp.step] at hstep
    cases hmsg : MessageOp.step r.context r.state kind with
    | done ex =>
      rw [hmsg] at hstep
      cases ex with
      | error e => cases e; cases hstep
      | ok st => cases hstep; exact .inl ⟨rfl, rfl⟩
    | spawn child p => rw [hmsg] at hstep; cases hstep
  all_goals
    have hstep := Except.ok.inj (inst.symm.trans ‹step r = .ok (.spawn _ _ _)›)
    dsimp only [NextOp.step] at hstep
    cases hmsg : MessageOp.step r.context r.state kind with
    | done ex =>
      rw [hmsg] at hstep
      cases ex with
      | error e => cases e; cases hstep
      | ok st => cases hstep
    | spawn child p =>
      rw [hmsg] at hstep
      cases hstep
      exact .inr ⟨_, _, rfl, rfl, by assumption⟩

/-- **What a `CALL` node hands its successor.** Either the call was refused before a child
(no spawn, flag `0`, the world kept), or the node spawned a child with result `r`, and then the
caller's return-data buffer is `r.output`, its output window `(oi, os)` holds that output's prefix
(on the memory extended for the call), and the flag is `0` on a failed child (world kept) or `1`
on a successful one, whose result carries the buffer and the resumed world. -/
theorem callNode_reply {nd nx : Frame.Run.Node} {gas target value ii size oi os : U256}
    {rest : List U256} (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .call)))
    (hn : nd.parentNext = some nx) (rules : nd.start.context.block.rules.stateGas = none)
    (args : nd.start.state.stack = gas :: target :: value :: ii :: size :: oi :: os :: rest) :
    (nodeSpawn nd = none ∧ nx.start.state.stack = 0 :: rest ∧
      nx.start.state.world = nd.start.state.world) ∨
    ∃ sp r, nodeSpawn nd = some sp ∧ sp.result = .ok r ∧
      nx.start.state.machine.returnData = r.output ∧
      nx.start.state.memory = (nd.start.state.memory.extends
        [(ii.toNat, size.toNat), (oi.toNat, os.toNat)]).write oi.toNat (r.output.take os.toNat) ∧
      ((r.failed = true ∧ nx.start.state.stack = 0 :: rest ∧
          nx.start.state.world = nd.start.state.world) ∨
        ∃ gasLeft meter sub trail,
          r = .success r.output gasLeft meter nx.start.state.world sub trail ∧
          nx.start.state.stack = 1 :: rest) := by
  rcases messageNode_resume hop hn with ⟨none, refused⟩ | ⟨sp, p, spawn, call, resume⟩
  · obtain ⟨w, st⟩ := message_step_done_eq_of_call args rules refused
    exact .inl ⟨none, st, w⟩
  obtain ⟨_, _, _, _, _, _, _, cpWorld, cpStack, cpMem, tgt⟩ := message_step_spawn_eq_of_call args rules call
  obtain ⟨r, result, hr⟩ := resumeCaller_ok resume
  have rd := resume_returnData hr
  rw [tgt] at rd
  have mem := resume_call_ok_memory tgt hr
  refine .inr ⟨sp, r, spawn, result, rd, by rw [mem, ← cpMem], ?_⟩
  rcases resume_call_result rules tgt hr with ⟨failed, st, w⟩ | ⟨out, g, meter, w, sub, trail, rfl, st, hw, _, _⟩
  · exact .inl ⟨failed, by rw [st, cpStack], w.trans cpWorld⟩
  · exact .inr ⟨g, meter, sub, trail, by rw [hw]; rfl, by rw [st, cpStack]⟩

/-! ### Carrying a reply along a walk -/

/-- **A walk that knows the return-data buffer**: if the buffer at `nd` is `out`, `R` holds at
`nd`. Quiet steps keep the buffer (`returnData_of_quiet`), so it passes over every step `R`
passes over; `cpsPre_returndatasize_reply` and `cpsPre_returndatacopy_reply` read it. -/
def WithReply (out : Bytes) (R : Frame.Run.Node → Option Frame.Run.Node → Prop) (nd : Frame.Run.Node)
    (endN : Option Frame.Run.Node) : Prop :=
  nd.start.state.machine.returnData = out → R nd endN

instance {out : Bytes} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : SpineStep R] :
    SpineStep (WithReply out R) where
  step hop quiet noStore next k := fun hr =>
    walk.step hop quiet noStore next (k ((returnData_of_quiet hop quiet next).trans hr))

instance {out : Bytes} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [walk : LoglessStep R] :
    LoglessStep (WithReply out R) where
  step hop quiet noStore noLog next k := fun hr =>
    walk.step hop quiet noStore noLog next (k ((returnData_of_quiet hop quiet next).trans hr))

instance {out : Bytes} {R : Frame.Run.Node → Option Frame.Run.Node → Prop} [cutR : SpineCut R] :
    SpineCut (WithReply out R) where
  cut hop quiet noStore last := fun _ => cutR.cut hop quiet noStore last

section

variable {out : Bytes} {R : Frame.Run.Node → Option Frame.Run.Node → Prop}
  {nd : Frame.Run.Node} {endN : Option Frame.Run.Node}

/-- Forget the reply (once it has been read). -/
theorem WithReply.drop (h : R nd endN) : WithReply out R nd endN := fun _ => h

/-- Start carrying the buffer the node has. -/
theorem WithReply.here (h : WithReply nd.start.state.machine.returnData R nd endN) : R nd endN :=
  h rfl

variable [walk : LoglessStep R] [cutR : SpineCut R] {c : Cert} {f : SFunc} {ctx : CallContext}
  {mem : Memory} {W : World}

/-- **`RETURNDATASIZE` with the reply known**: it pushes the reply's length. -/
theorem cpsPre_returndatasize_reply {st : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .returndatasize) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = st) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = out.length.toU256 :: st → nx.start.state.memory.ByteEq mem →
      nx.start.state.world = W → WithReply out R nx endN) : WithReply out R nd endN := by
  intro hr
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_returndatasize hrun
    rw [hst, hr] at hst'
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' ((parentNext_context hpn).1.trans hctx)
      hst' (byteEq_of_eq hmem' hmem) (hw'.trans hw) ((NextOp.Run.returnData_eq
        (fun _ h => by cases h) hrun).trans hr))

/-- **`RETURNDATACOPY` with the reply known**: it goes on only inside the reply, and then writes
the named slice of it. (Out of bounds, the node is the frame's last: `returndatacopy_last`, the
`cut` case here.) -/
theorem cpsPre_returndatacopy_reply {d o sz : U256} {rest : List U256}
    (hs : SFunc.RunPrefix c nd (.next (.plain .returndatacopy) f) endN) (hctx : nd.start.context = ctx)
    (hst : nd.start.state.stack = d :: o :: sz :: rest) (hmem : nd.start.state.memory.ByteEq mem)
    (hw : nd.start.state.world = W)
    (k : ∀ nx, SFunc.RunPrefix c nx f endN → nx.start.context = ctx →
      nx.start.state.stack = rest → o.toNat + sz.toNat ≤ out.length →
      nx.start.state.memory.ByteEq (mem.write d.toNat (out.sliceD o.toNat sz.toNat 0)) →
      nx.start.state.world = W → WithReply out R nx endN) : WithReply out R nd endN := by
  intro hr
  cases hs with
  | cut hop hpn => exact cutR.cut hop rfl (by intro h; cases h) hpn
  | next hop hrun hpn _ hs' =>
    obtain ⟨hst', hmem', hw'⟩ := step_returndatacopy hst hrun
    have within := step_returndatacopy_within hst hrun
    rw [hr] at hmem' within
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) hpn (k _ hs' ((parentNext_context hpn).1.trans hctx)
      hst' within (byteEq_of_eq hmem' (byteEq_write hmem _ _)) (hw'.trans hw)
      ((NextOp.Run.returnData_eq (fun _ h => by cases h) hrun).trans hr))

/-- **Enter an internal helper, for any walk whose predicate ignores where the walk ends**: the
helper's body is walked from its entry, and the caller's continuation is handed over at the
helper's return. (`Ahead.enterCall`, `SAhead.enterCall`, `EAhead.enterCall` and
`FinishAhead.enterCall` are instances.) -/
theorem cpsPre_enterCall (irr : ∀ x e e', R x e → R x e') {idx : Nat} {gf : SFunc} {d : U256}
    {rest : List U256} (found : c.prog[idx]? = some gf)
    (run : SFunc.RunPrefix c nd (.callNext idx f) endN)
    (hc : nd.start.context = ctx) (hst : nd.start.state.stack = d :: rest)
    (hm : nd.start.state.memory.ByteEq mem) (hw : nd.start.state.world = W)
    (k : ∀ nx ek, SFunc.RunPrefix c nx gf ek → nx.start.context = ctx →
      nx.start.state.stack = rest → nx.start.state.memory.ByteEq mem → nx.start.state.world = W →
      (∀ mid, ek = some mid → SFunc.RunPrefix c mid f endN) → R nx ek) : R nd endN := by
  cases run with
  | cut hop hpn => exact irr _ _ _ (cutR.cut hop rfl (by intro h; cases h) hpn)
  | callHalt d' hg hop next burn subrun =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) next (irr _ _ _
      (k _ none subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw) (fun _ h => by cases h)))
  | @callRet _ nx mid _ e _ _ _ d' _ hg hop next burn subrun _ cont =>
    cases Option.some.inj (hg.symm.trans found)
    have st := burn.stack_eq
    rw [hst, List.singleton_append] at st
    exact walk.step hop rfl (by intro h; cases h) (by intro _ h; cases h) next (irr _ _ _
      (k nx (some mid) subrun ((parentNext_context next).1.trans hc) (List.cons.inj st).2.symm
        (byteEq_of_eq burn.memory_eq hm) (burn.world_eq.trans hw)
        (fun _ h => by cases Option.some.inj h; exact cont)))

end

end Blanc.Lift
