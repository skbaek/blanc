import Blanc.Lift.SpineCall
import Blanc.Chain.CodeHistoryRoute

/-! # A `DELEGATECALL` that resumes with a nonzero flag

Contract-neutral (goal `blanc-uniswap-line-v1`, the USDC proxy). The `DELEGATECALL` counterpart
of `callNode_success`: without state gas, a `DELEGATECALL` whose caller resumes with a nonzero
flag spawned a child, with the caller's caller and recipient and the memory window's bytes as
calldata, and that child's result is a success.
-/

namespace Blanc.Lift

open Jaune Blanc.Chain

private theorem dc_charge {pre post : Frame.State} {cost : Nat} (h : pre.chargeGas cost = .ok post) :
    post.stack = pre.stack ∧ post.memory = pre.memory := by
  unfold Frame.State.chargeGas Frame.State.liftMachine Machine.chargeGas at h
  split at h
  · cases h
  · rename_i m hc
    cases h
    split at hc
    · cases hc
    · cases hc
      exact ⟨rfl, rfl⟩

private theorem dc_access (rules : ForkRules) (s : Frame.State) (a : Address) :
    (ForkRules.accessDelegation rules s a).2.2.2.2.stack = s.stack ∧
      (ForkRules.accessDelegation rules s a).2.2.2.2.memory = s.memory := by
  unfold ForkRules.accessDelegation GasSchedule.accessDelegation
  split
  · dsimp only
    split <;> exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

/-- **The shape of a `DELEGATECALL` step** without state gas: it faults, or it is `prepareCall`
from a state whose stack is the one below the six operands and whose memory is the site's,
extended, for the caller's caller and recipient. -/
theorem delegatecall_step_shape {ctx : CallContext} {s : Frame.State}
    {gas target ii size oi os : U256} {rest : List U256}
    (hs : s.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (hn : ctx.block.rules.stateGas = none) :
    (∃ e, MessageOp.step ctx s .delegatecall = .done (.error e)) ∨
      ∃ v : Frame.State, ∃ stipend nca code dp, v.stack = rest ∧ v.memory = s.memory ∧
        MessageOp.step ctx s .delegatecall =
          prepareCall.step ctx (v.extendMemoryForAccesses [⟨ii.toNat, size.toNat⟩, ⟨oi.toNat, os.toNat⟩])
            stipend ctx.value ctx.caller ctx.recipient nca false false ii.toNat size.toNat oi.toNat
            os.toNat code dp := by
  rcases s with ⟨⟨operands, memory, gasLeft, stateGas, returnData⟩, world, substate, trail⟩
  change operands = _ at hs
  subst operands
  simp only [MessageOp.step, hn, bind, Except.bind, Frame.State.pop, Frame.State.popToNat,
    Frame.State.popToAddress, Frame.State.liftMachineValue, Machine.popToNat,
    Machine.popToAddress, Machine.pop, Frame.State.withMachine]
  split
  · rename_i e _
    exact .inl ⟨e, rfl⟩
  · rename_i v charge
    refine .inr ⟨v, _, _, _, _, ?_, ?_, rfl⟩
    · refine (dc_charge charge).1.trans ((dc_access _ _ _).1.trans ?_)
      cases ctx.block.rules.access <;> rfl
    · refine (dc_charge charge).2.trans ((dc_access _ _ _).2.trans ?_)
      cases ctx.block.rules.access <;> rfl

private theorem dc_spawn {r : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (hop : r.context.code.getOp r.pc = some (.next (.message .delegatecall)))
    (hs : step r = .ok (.spawn f p pc)) : MessageOp.step r.context r.state .delegatecall = .spawn f p := by
  obtain ⟨op, hop', hm⟩ := spawn_opcode hs
  have e : some (Op.next (.message op)) = some (.next (.message .delegatecall)) := hop'.symm.trans hop
  cases e
  exact hm

private theorem dc_refused {ctx : CallContext} {s s' : Frame.State} {gas : Nat} {value : U256}
    {caller target codeAddress : Address} {transfer static : Bool} {ii il oi ol : Nat}
    {code : ByteArray} {dp : Bool}
    (h : prepareCall.step ctx s gas value caller target codeAddress transfer static ii il oi ol code dp =
      .done (.ok s')) : s'.stack = 0 :: s.stack := by
  unfold prepareCall.step at h
  split at h
  · simp only [MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i hp
      split at hp
      · cases hp
      · rename_i pushed hpush
        cases hp
        cases h
        unfold Frame.State.push Frame.State.liftMachine Machine.push at hpush
        split at hpush
        · cases hpush
        · cases hpush
          rename_i hm
          split at hm
          · cases hm
            rfl
          · cases hm
  · cases h

private theorem dc_outcome {nd nx : Frame.Run.Node}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .delegatecall)))
    (hn : nd.parentNext = some nx) :
    (MessageOp.step nd.start.context nd.start.state .delegatecall = .done (.ok nx.start.state)) ∨
    ∃ sp p, nodeSpawn nd = some sp ∧
      MessageOp.step nd.start.context nd.start.state .delegatecall = .spawn sp.child p ∧
      resumeCaller nd.start.context.block.rules sp.child p sp.result = .ok nx.start.state := by
  have inst := step_of_next hop
  rcases nd with ⟨r, out, run⟩
  cases run <;> simp only [Frame.Run.Node.parentNext, reduceCtorEq] at hn
  all_goals obtain ⟨rfl⟩ := Option.some.inj hn
  case next h _ =>
    have hstep := Except.ok.inj (inst.symm.trans h)
    dsimp only [NextOp.step] at hstep
    cases hmsg : MessageOp.step r.context r.state .delegatecall with
    | done ex =>
      rw [hmsg] at hstep
      cases ex with
      | error e => cases e; cases hstep
      | ok st => cases hstep; exact .inl rfl
    | spawn child p => rw [hmsg] at hstep; cases hstep
  all_goals exact .inr ⟨_, _, rfl, dc_spawn hop (by assumption), by assumption⟩

/-- **A `DELEGATECALL` resumed with a nonzero flag succeeded**: its node spawned a child with the
caller's caller and recipient and the memory window's bytes as calldata, and the child's result
is a success. -/
theorem delegatecallNode_success {nd nx : Frame.Run.Node} {gas target ii size oi os flag : U256}
    {rest : List U256}
    (hop : nd.start.context.code.getOp nd.start.pc = some (.next (.message .delegatecall)))
    (hn : nd.parentNext = some nx) (rules : nd.start.context.block.rules.stateGas = none)
    (args : nd.start.state.stack = gas :: target :: ii :: size :: oi :: os :: rest)
    (returned : nx.start.state.stack = flag :: rest) (success : flag ≠ 0) :
    ∃ sp, nodeSpawn nd = some sp ∧
      sp.child.message.context.caller = nd.start.context.caller ∧
      sp.child.message.context.recipient = nd.start.context.recipient ∧
      sp.child.message.context.calldata = (nd.start.state.memory.read ii.toNat size.toNat).1 ∧
      ∃ out gasLeft meter w sub trail, sp.result = .ok (.success out gasLeft meter w sub trail) := by
  rcases delegatecall_step_shape args rules with ⟨e, he⟩ | ⟨v, stipend, nca, code, dp, vst, vmem, hstep⟩
  · rcases dc_outcome hop hn with h | ⟨sp, p, _, h, _⟩ <;> rw [he] at h <;> cases h
  rcases dc_outcome hop hn with refused | ⟨sp, p, spawn, call, resume⟩
  · rw [hstep] at refused
    have st := dc_refused refused
    rw [returned] at st
    exact (success (List.cons.inj st).1).elim
  · rw [hstep] at call
    unfold prepareCall.step at call
    split at call
    · simp only [MessageOp.Outcome.ofExcept, bind, Except.bind, pure, Except.pure] at call
      split at call
      · cases call
      · rename_i hp
        split at hp
        · cases hp
        · have e1 := Except.ok.inj hp
          rw [call] at e1
          cases e1
    · simp only [MessageOp.Outcome.spawn.injEq] at call
      obtain ⟨hchild, hp⟩ := call
      obtain ⟨r, result, hr⟩ := resumeCaller_ok resume
      rw [← hp] at hr
      have hcp : sp.child.checkpoint.stack = rest := by
        rw [← hchild]
        exact vst
      rw [← hchild] at hr
      rcases resume_call_result rules rfl hr with ⟨_, st, _⟩ | ⟨out, gasLeft, meter, w, sub, trail, rfl, _⟩
      · rw [returned] at st
        exact (success (List.cons.inj st).1).elim
      · refine ⟨sp, spawn, by rw [← hchild]; rfl, by rw [← hchild]; rfl, ?_, out, gasLeft, meter, w, sub,
          trail, result⟩
        rw [← hchild]
        simp only [callMessage, Frame.State.withReturnData, Frame.State.withMachine,
          Frame.State.memory, Frame.State.extendMemoryForAccesses, Machine.extendMemoryForAccesses,
          Memory.read, Memory.extends]
        exact congrArg (fun m : Memory => Array.sliceD m.data ii.toNat size.toNat 0) vmem

end Blanc.Lift
