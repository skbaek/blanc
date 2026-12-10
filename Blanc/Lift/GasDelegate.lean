import Blanc.Lift.GasWalk

/-!
# A `DELEGATECALL`, forward (contract-neutral)

The `DELEGATECALL` analogues of `Forward.step_call` and `enter_call_fresh`:

* `Forward.step_delegatecall`: under a fork with no state gas and EIP-2929 access, with the six
  operands on the stack, a code address whose code is not a delegation designator, depth left
  and gas for the access and the extension, the step opens the child: the caller's own context
  (caller, recipient, value) run with the code address's code, no value moved, not static unless
  the caller is.
* `enter_delegate_fresh`: such a child (it moves no value) whose code address is not a
  precompile enters its code as a fresh frame on its checkpoint's world.
-/

namespace Blanc.Lift

open Jaune

/-- **A `DELEGATECALL` opens its child.** Under a fork with no state gas and EIP-2929 access,
with the six operands on the stack, a code address whose code is not a delegation designator,
depth left, and gas for the access and the extension: the step spawns the child, run in the
caller's context (its caller, recipient and value) with the code address's code and no value
moved, and the caller's checkpoint is `callCheckpoint`. `cost` and `grant` are the two
components of Jaune's `MessageCall.gasCostAndChildGas`. -/
theorem Forward.step_delegatecall {r : Frame.Running}
    (hdec : NextOp.At r.context.code r.pc (.message .delegatecall))
    (hsg : r.context.block.rules.stateGas = none)
    (hacc : r.context.block.rules.access = .eip2929)
    {gas callee inI inS outI outS : U256} {rest : List U256}
    (hs : r.state.machine.stack = gas :: callee :: inI :: inS :: outI :: outS :: rest)
    (hnd : getDelegatedCodeAddress (r.state.code callee.toAddress) = none)
    (hdepth : r.context.depthLeft ≠ 0)
    {ext : Nat} (hext : calculateMemoryGasCost (memorySizeAfterAccesses r.state.machine.memory.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) -
        calculateMemoryGasCost r.state.machine.memory.size = ext)
    (hpay : r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses + ext ≤
      r.state.machine.gasLeft)
    {cost grant : Nat}
    (hq : MessageCall.gasCostAndChildGas 0 gas.toNat r.state.machine.gasLeft ext
      (r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses) =
        (cost, grant)) :
    step r = .ok (.spawn
      ⟨callMessage r.context grant r.context.value r.context.caller r.context.recipient
        callee.toAddress false false
        (Array.sliceD r.state.machine.memory.data inI.toNat inS.toNat 0)
        (r.state.code callee.toAddress) false,
        callCheckpoint r.state callee.toAddress rest (cost + ext)
          [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]⟩
      ⟨.call outI.toNat outS.toNat, false⟩ (r.pc + 1)) := by
  have e1 : cost = (MessageCall.gasCostAndChildGas 0 gas.toNat r.state.machine.gasLeft ext
      (r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses)).1 := by
    rw [hq]
  have e2 : grant = (MessageCall.gasCostAndChildGas 0 gas.toNat r.state.machine.gasLeft ext
      (r.context.block.rules.gas.accessCost callee.toAddress r.state.accessedAddresses)).2 := by
    rw [hq]
  subst e1 e2
  clear hq
  obtain ⟨pc, ctx, ⟨⟨stk, mem, gl, sg, rd⟩, w, sub, tr⟩⟩ := r
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state,
    Frame.State.accessedAddresses] at hdec hsg hacc hs hnd hdepth hext hpay ⊢
  subst hs
  have hcost := callCost_le (gas := gas.toNat) (cs := Gas.callStipend) hpay
  have hd : ∀ m : Machine, ForkRules.accessDelegation ctx.block.rules
      (Frame.State.addAccessedAddress ⟨m, w, sub, tr⟩ callee.toAddress) callee.toAddress =
        ⟨false, callee.toAddress, Frame.State.code ⟨m, w, sub, tr⟩ callee.toAddress, 0,
          Frame.State.addAccessedAddress ⟨m, w, sub, tr⟩ callee.toAddress⟩ :=
    fun m => accessDelegation_of_none _ _ _ hnd
  rw [step_of_next hdec]
  simp only [NextOp.step, MessageOp.step, hsg, hacc, MessageOp.Outcome.ofExcept,
    MessageOp.Outcome.toStep, NextOp.size, Frame.State.pop, Frame.State.popToAddress,
    Frame.State.popToNat, Frame.State.liftMachineValue, Machine.pop, Machine.popToAddress,
    Machine.popToNat, bind, Except.bind, pure, Except.pure, Frame.State.withMachine, hd]
  simp only [Frame.State.gasLeft, Frame.State.memoryExpansionCost, Frame.State.accessedAddresses,
    Frame.State.addAccessedAddress, Frame.State.withSubstate, Machine.memoryExpansionCost, hext,
    Nat.add_zero, Frame.State.chargeGas,
    Frame.State.liftMachine, Machine.chargeGas, safeSub, hcost, Frame.State.withMachine,
    prepareCall.step, hdepth]
  rfl

/-- **A child that moves no value enters fresh.** A call-kind child whose message moves no value
(a `DELEGATECALL`'s) and whose code address is not a precompile enters its code at pc `0` in its
message's context, with an empty stack and memory, its message's gas, and its checkpoint's
world. -/
theorem enter_delegate_fresh {f : Frame} {a : Address} (hk : f.message.kind = .call)
    (ht : f.message.transfersValue = false) (hca : f.message.codeAddress = some a)
    (hp : ¬ f.message.context.block.rules.isPrecompile a) :
    ∃ cr, enter f = .run cr ∧ cr.pc = 0 ∧ cr.context = f.message.context ∧
      Sh f.checkpoint.world cr.state [] Memory.empty f.message.gas 0 := by
  have hw : f.enteredWorld = f.checkpoint.world := by
    unfold Frame.enteredWorld
    rw [hk]
  have hn : ¬ (f.message.transfersValue = true ∧ f.message.context.value ≠ 0) := by
    rw [ht]
    exact fun h => Bool.false_ne_true h.1
  have entered : enter f = .run (Frame.entered f f.startState f.checkpoint.world) := by
    refine MessageExecution.enterWith_eq_run_of_notPrecompile f f.startState f.checkpoint.world a
      ?_ hca hp
    unfold Message.transfer
    rw [hw, ite_eq_right hn]
  exact ⟨_, entered, rfl, rfl, Sh.entered f⟩

/-- **The `DELEGATECALL` step of a walk.** At an `Sh` whose stack holds the `GAS` word `G − c`
(so the requested gas covers what is left), a code address and two windows inside the memory,
under a covered fork, with the code address's code not a delegation designator, depth left and
`c + 2600 ≤ G < 2^256`: the step opens the child for an access price `acc ≤ 2600`. The child's
message runs the code address's code in the frame's own context (its caller, recipient and
value), moving no value, on the bytes of the input window, with `except64th (G − c − acc)` gas;
the caller's checkpoint (`callCheckpoint`) has paid that and the access. -/
theorem Sh.delegatecall_step {code : ByteArray} {ctx : CallContext} {W : World} {pc : Nat}
    {s : Frame.State} {callee inI inS outI outS : U256}
    {S : List U256} {m : Memory} {G c : Nat}
    (h : Sh W s ((G - c).toU256 :: callee :: inI :: inS :: outI :: outS :: S) m G c)
    (hc : ctx.code = code) (hdec : nextAt code pc (.message .delegatecall) = true)
    (hf : WalkRules ctx.block.fork)
    (hnd : getDelegatedCodeAddress (W.state.get callee.toAddress).code = none)
    (hdepth : ctx.depthLeft ≠ 0)
    (hext : calculateMemoryGasCost (memorySizeAfterAccesses m.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) - calculateMemoryGasCost m.size = 0)
    (hg : c + 2600 ≤ G) (hG : G < 2 ^ 256) :
    ∃ acc, acc ≤ 2600 ∧ step ⟨pc, ctx, s⟩ = .ok (.spawn
      ⟨callMessage ctx (except64th (G - c - acc)) ctx.value ctx.caller ctx.recipient
          callee.toAddress false false (Array.sliceD m.data inI.toNat inS.toNat 0)
          (W.state.get callee.toAddress).code false,
        callCheckpoint s callee.toAddress S (except64th (G - c - acc) + acc)
          [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]⟩
      ⟨.call outI.toNat outS.toNat, false⟩ (pc + 1)) := by
  have hacc : ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses ≤ 2600 := by
    rw [show ctx.block.rules.gas = pragueGasSchedule from (forks_gas _ hf).1]
    exact accessCost_le_cold _ _
  have hgl : s.machine.gasLeft = G - c := h.gas
  have hcover : G - c ≤ ((G - c).toU256).toNat := by
    rw [U256.toNat_toU256_of_lt (by omega)]
  have hext' : calculateMemoryGasCost (memorySizeAfterAccesses s.machine.memory.size
      [(inI.toNat, inS.toNat), (outI.toNat, outS.toNat)]) -
        calculateMemoryGasCost s.machine.memory.size = 0 := by
    rw [h.memory]
    exact hext
  have hq : MessageCall.gasCostAndChildGas 0 ((G - c).toU256).toNat s.machine.gasLeft 0
      (ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses) =
        (except64th (G - c -
            ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses) +
          ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses,
        except64th (G - c -
          ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses)) := by
    have hq := callQuote_eq (gas := ((G - c).toU256).toNat) (gasLeft := G - c)
      (memoryCost := 0)
      (extraGas := ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses)
      (cs := Gas.callStipend) hcover (by omega)
    rw [Nat.sub_zero] at hq
    rw [hgl]
    exact hq
  have hs := Forward.step_delegatecall (r := ⟨pc, ctx, s⟩)
    (dec_next hc hdec)
    (forks_gas _ hf).2 (forks_access _ hf).2 h.stack
    (by
      show getDelegatedCodeAddress (Jaune.State.get s.world.state _).code = none
      rw [h.world]
      exact hnd)
    hdepth hext'
    (by
      show ctx.block.rules.gas.accessCost callee.toAddress s.accessedAddresses + 0 ≤
        s.machine.gasLeft
      rw [hgl]
      omega)
    hq
  dsimp only [Frame.State.code, Frame.State.account, Frame.State.state, Nat.add_zero] at hs
  rw [h.memory, h.world] at hs
  exact ⟨_, hacc, hs⟩

/-- **A child's successful settlement leaves it at most its grant.** A child that enters its code
and runs to an exit whose settlement is a result `v` hands back at most the gas its message
carried. -/
theorem settled_gasLeft_le {f : Frame} {cr : Frame.Running} {raw : Frame.Exit}
    {v : Frame.Result} (he : enter f = .run cr) (run : Frame.Run cr (.exit (.ok raw)))
    (hv : settle f raw = .ok v) : v.gasLeft ≤ f.message.gas := by
  have hx : Frame.run cr = .ok raw := (Frame.run_iff cr _).mp ⟨run⟩
  have bound := Frame.runFueled_settledGasLe _ cr
    ((Frame.runFueled_run_sufficientFuel cr).trans (congrArg some hx))
  rw [enter_run_gasMeasure he] at bound
  have hm := settle_gasLe bound hv
  have hl : v.gasLeft ≤ v.gasMeasure := by
    change v.gasLeft ≤ v.gasLeft + v.stateGas.spilled + v.stateGas.committedSpill
    omega
  omega

end Blanc.Lift
