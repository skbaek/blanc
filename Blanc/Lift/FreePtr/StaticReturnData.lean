import Blanc.Lift.StepFacts

/-!
# Return data after `STATICCALL` is shorter than `2 ^ 160` bytes

Jaune proves the `CALL` case (`MessageOp.step_call_returnData_length_lt_two_pow_160`); this module
proves the `STATICCALL` case on Blanc's side, from the same public pieces
(`call_spawn_enter_reply_bound`, `charged_call_input_length_lt_two_pow_160`): on a fork without state
gas, a caller whose memory potential is below `2 ^ 256` receives fewer than `2 ^ 160` bytes of
return data, whether the call is refused at the depth limit or spawns a child. The free-pointer
checker reads it as its `rdsLe (memCap - 1)` fact after `STATICCALL` (and after `CALL`, through
`step_call_returnData_lt_of_potential`).
-/

namespace Blanc.Lift.FreePtr

open Jaune

/-- What a message operation's outcome guarantees about the caller's return data. -/
private def ReplyBound (rules : ForkRules) : MessageOp.Outcome → Prop
  | .done x => ∀ t, x = .ok t → t.returnData.length < 2 ^ 160
  | .spawn child p => ∀ t, ((match enter child with
      | .done result => result | .run cr => Frame.run cr >>= settle child) >>=
      resume rules p child.checkpoint) = .ok (.ok t) → t.returnData.length < 2 ^ 160

private theorem ofExcept_reply {rules : ForkRules} {x}
    (h : Walk (fun _ => True) (ReplyBound rules) x) :
    ReplyBound rules (MessageOp.Outcome.ofExcept x) := by
  cases x with
  | error e => intro t ht; cases ht
  | ok result => exact h

private theorem push_returnData {s t : Frame.State} {w : U256} (h : s.push w = .ok t) :
    t.returnData = s.returnData := by
  unfold Frame.State.push Frame.State.liftMachine Machine.push at h
  by_cases hs : s.machine.stack.length < 1024 <;>
    simp only [hs, ite_true, ite_false, Except.ok.injEq, reduceCtorEq] at h
  subst t
  rfl

private theorem prepareCall_reply
    (ctx : CallContext) (s : Frame.State) (gas : Nat) (value : U256)
    (caller target codeAddress : Address) (transfer staticCall : Bool) (ii il oi ol : Nat)
    (code : ByteArray) (disabled : Bool) (hn : ctx.block.rules.stateGas = none)
    (hgas : gas < 2 ^ 256 + Gas.callStipend) (hi : il < 2 ^ 160) :
    ReplyBound ctx.block.rules (prepareCall.step ctx s gas value caller target codeAddress
      transfer staticCall ii il oi ol code disabled) := by
  unfold prepareCall.step
  split
  · apply ofExcept_reply
    apply Walk.bind (P := fun t => t.returnData = [])
    · cases hp : ((s.withReturnData []).withGasLeft ((s.withReturnData []).gasLeft + gas)).push 0 with
      | error f => trivial
      | ok t => exact push_returnData hp
    · intro t ht post hpost
      cases hpost
      rw [ht]
      decide
  · intro post hpost
    apply call_spawn_enter_reply_bound (x := .ok post) (i := oi) (n := ol) (ht := rfl) hn _ hgas hpost
    change (Jaune.Array.sliceD _ ii il 0).length < _
    rwa [memory_slice_length]

private theorem charge_reply {s t : Frame.State} (cost ii il oi ol : Nat) (hm : t.machine = s.machine)
    (hp : Machine.memoryPotential s.machine < 2 ^ 256) :
    Walk (fun _ => True) (fun _ => il < 2 ^ 160)
      (t.chargeGas (cost + s.memoryExpansionCost [(ii, il), (oi, ol)])) := by
  have he := congrArg (fun m : Machine => m.memoryExpansionCost [(ii, il), (oi, ol)]) hm
  change t.memoryExpansionCost _ = s.memoryExpansionCost _ at he
  rw [← he]
  cases hc : t.chargeGas (cost + t.memoryExpansionCost [(ii, il), (oi, ol)]) with
  | error e => trivial
  | ok charged => exact charged_call_input_length_lt_two_pow_160 _ _ _ _ _ hc (hm ▸ hp)

local macro "reply_stack_simp" : tactic => `(tactic|
  simp only [Frame.State.pop, Frame.State.popToAddress, Frame.State.popToNat,
    Frame.State.liftMachineValue, Machine.popToNat, Machine.popToAddress, Machine.pop,
    Frame.State.withMachine, bind, Except.bind, Pure.pure, Except.pure, MessageOp.Outcome.ofExcept])

private theorem staticcall_reply_fixed
    (ctx : CallContext) (s : Frame.State) (gas callee ii il oi ol : U256) (rest : List U256)
    (hs : s.stack = gas :: callee :: ii :: il :: oi :: ol :: rest)
    (hn : ctx.block.rules.stateGas = none) (hpot : Machine.memoryPotential s.machine < 2 ^ 256) :
    ReplyBound ctx.block.rules (MessageOp.step ctx s .staticcall) := by
  rcases s with ⟨⟨stack, mem, left, meter, rd⟩, world, sub, trail⟩
  change stack = _ at hs
  subst stack
  simp only [MessageOp.step, hn]
  apply ofExcept_reply
  reply_stack_simp
  refine Walk.bind (charge_reply _ _ _ _ _ ?_ ?_) ?_
  · rw [ForkRules.accessDelegation_machine]; split <;> rfl
  · exact hpot
  · intro charged bound
    apply prepareCall_reply
    · exact hn
    · exact MessageCall.gasCostAndChildGas_child_below_word_limit_plus_stipend 0 ..
    · exact bound

private theorem staticcall_reply_paid (ctx : CallContext) (s : Frame.State)
    (hn : ctx.block.rules.stateGas = none) (hpot : Machine.memoryPotential s.machine < 2 ^ 256) :
    ReplyBound ctx.block.rules (MessageOp.step ctx s .staticcall) := by
  rcases s with ⟨⟨stack, mem, left, meter, rd⟩, world, sub, trail⟩
  rcases stack with _ | ⟨gas, _ | ⟨callee, _ | ⟨ii, _ | ⟨il, _ | ⟨oi, _ | ⟨ol, rest⟩⟩⟩⟩⟩⟩
  all_goals first
    | exact staticcall_reply_fixed _ _ _ _ _ _ _ _ _ rfl hn hpot
    | (simp only [MessageOp.step, hn]; reply_stack_simp; intro t ht; cases ht)

private theorem exec_eq_ok_of_execFueled {r : Frame.Running} {fuel : Nat} {e : Frame.Exit}
    (h : (Frame.runFueled r fuel).run = some (.ok e)) : Frame.run r = .ok e := by
  have h1 := Frame.runFueled_run_mono fuel r
    (Nat.le_max_left fuel (sufficientFuel r.state.machine.gasMeasure)) h
  have h2 := Frame.runFueled_run_mono (sufficientFuel r.state.machine.gasMeasure) r
    (Nat.le_max_right fuel (sufficientFuel r.state.machine.gasMeasure))
    (Frame.runFueled_run_sufficientFuel r)
  rw [h1] at h2
  exact (Option.some.inj h2).symm

/-- A reply bound on the step's outcome bounds the return data of every run of the operation. -/
private theorem run_returnData_of_reply {ctx : CallContext} {s s' : Frame.State} {op : MessageOp}
    (hb : ReplyBound ctx.block.rules (MessageOp.step ctx s op))
    (run : NextOp.Run ctx s (.message op) s') : s'.returnData.length < 2 ^ 160 := by
  obtain ⟨pc, pc', h | ⟨child, p, r, h, hret, hr⟩⟩ := run
  · simp only [NextOp.step] at h
    rcases ho : MessageOp.step ctx s op with ex | ⟨child, p⟩ <;> rw [ho] at h
    · rw [ho] at hb
      cases ex <;> simp only [MessageOp.Outcome.toStep, Step.ofHalt, reduceCtorEq,
        Step.next.injEq] at h
      exact hb s' (congrArg Except.ok h.2)
    · cases h
  · simp only [NextOp.step] at h
    rcases ho : MessageOp.step ctx s op with ex | ⟨child', p'⟩ <;> rw [ho] at h
    · cases ex <;> cases h
    · cases h
      rw [ho] at hb
      apply hb s'
      cases hret with
      | done hd =>
        rw [hd]
        simp only [bind, Except.bind]
        exact hr
      | run he hcr hsettle =>
        rw [he]
        simp only [exec_eq_ok_of_execFueled hcr, bind, Except.bind, hsettle]
        exact hr

/-- **`STATICCALL` leaves fewer than `2 ^ 160` bytes of return data** when the caller's memory
potential is below `2 ^ 256`, on a fork without state gas. -/
theorem step_staticcall_returnData_lt {ctx : CallContext} {s s' : Frame.State}
    (hn : ctx.block.rules.stateGas = none) (hpot : Machine.memoryPotential s.machine < 2 ^ 256)
    (run : NextOp.Run ctx s (.message .staticcall) s') :
    s'.returnData.length < 2 ^ 160 :=
  run_returnData_of_reply (staticcall_reply_paid ctx s hn hpot) run

/-- **`CALL` leaves fewer than `2 ^ 160` bytes of return data** under the same potential bound
(Jaune's `MessageOp.step_call_returnData_length_lt_two_pow_160`, read over a run). -/
theorem step_call_returnData_lt_of_potential {ctx : CallContext} {s s' : Frame.State}
    (hn : ctx.block.rules.stateGas = none) (hpot : Machine.memoryPotential s.machine < 2 ^ 256)
    (run : NextOp.Run ctx s (.message .call) s') :
    s'.returnData.length < 2 ^ 160 := by
  have h := MessageOp.step_call_returnData_length_lt_two_pow_160 ctx s hn hpot
  apply run_returnData_of_reply (op := .call) _ run
  rcases ho : MessageOp.step ctx s .call with x | ⟨child, p⟩ <;> rw [ho] at h
  · exact h
  · exact h

end Blanc.Lift.FreePtr
