import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallbackGas

/-! # The manager's unlock and the position owner's actual callback

The owner here is the manager's caller. The withdrawal request and its
two currencies determine the callback bytes. The owner's code is a
parameter. Its continuation receives the actual entry, with the manager
unlocked, the original block, and the gas and depth granted by the CALL.
The callback's recorded calls survive the manager's final lock write.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4

/-- Entry of the actual callback spawned by this unlock. -/
def Lp.OwnerEntry (unlock callback : Frame) (state : Frame.State) : Prop :=
  ∃ (entered site : Frame.Running) (q : Pending) (pc : Nat),
    enter unlock = .run entered ∧ Nonempty (Frame.Run.Prefix entered site) ∧
    step site = .ok (.spawn callback q pc) ∧
    enter callback = .run ⟨0, callback.message.context, state⟩

/-- The manager keeps the owner's callback and its recorded calls.
The only write on return is transient. -/
def Lp.OwnerCallbackKept (Qc : World → List CallView.Item → Prop)
    (final : World) (items : List CallView.Item) : Prop :=
  CallView.CallsAre items [fun callback inside =>
    callback.ranCode = true ∧ CallView.succeeded callback.result = true ∧
    (∃ cr raw, ∃ run : Frame.Run cr (.exit raw),
      cr.context = callback.message.context ∧ inside = CallView.tried run) ∧
    ∃ wc, final.state = wc.state ∧ Qc wc (CallView.calls inside)]

/-- Unlock for an arbitrary owner with installed, nondelegating code.
The continuation supplies the callback walk and its settled count.
Entry, the call packet, gas bounds, decoding and relocking follow here. -/
theorem Lp.manager_unlock_for_owner {f : Frame} {owner : Address} {ownerCode : ByteArray}
    {t : U256} {x min0 min1 : Nat} {c0 c1 r : Address}
    {Qc : World → List CallView.Item → Prop}
    (req : PoolManager.GasUnlock.Req f.message.context)
    (packet : f.message.context.calldata = Lp.unlockCalldata t x min0 min1 c0 c1 r)
    (kind : f.message.kind = .call) (callee : f.message.codeAddress = some manager)
    (recipient : f.message.context.recipient = manager)
    (caller : f.message.context.caller = owner)
    (installed : f.checkpoint.world.state.getCode owner = ownerCode)
    (notPrecompile : ¬ f.message.context.block.rules.isPrecompile manager)
    (ownerOrdinary : ¬ f.message.context.block.rules.isPrecompile owner)
    (locked : Locked f.checkpoint.world)
    (ordinary : getDelegatedCodeAddress ownerCode = none)
    (warm : owner ∈ f.checkpoint.accessedAddresses)
    (managerWarm : manager ∈ f.checkpoint.accessedAddresses)
    (depth : f.message.context.depthLeft ≠ 0)
    (gas : 58730 ≤ f.message.gas) (width : f.message.gas < 2 ^ 256)
    (execute : ∀ (child : Frame) (state : Frame.State),
      child.message.context.recipient = owner →
      child.message.context.code = ownerCode →
      child.message.context.caller = manager →
      child.message.context.value = 0 →
      child.message.context.isStatic = false →
      child.message.context.depthLeft = f.message.context.depthLeft - 1 →
      child.message.context.block = f.message.context.block →
      child.message.context.calldata = Lp.callbackCalldataWith t x min0 min1 c0 c1 r →
      child.checkpoint.world = Lp.unlockedWorld f.checkpoint.world →
      except64th (f.message.gas - 1190) ≤ child.message.gas →
      child.message.gas ≤ f.message.gas →
      child.message.gas < 2 ^ 256 →
      Sh (Lp.unlockedWorld f.checkpoint.world) state [] Memory.empty child.message.gas 0 →
      manager ∈ state.accessedAddresses →
      Lp.OwnerEntry f child state →
      ∃ out, RunKeeps ⟨0, child.message.context, state⟩
        (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out)) (Qc out.world) ∧
        (out.world.transientStorage.getD manager .empty).get PoolManager.countSlotU256 = 0) :
    ∃ running out, enter f = .run running ∧
      RunKeeps running (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
        (Lp.OwnerCallbackKept Qc out.world) ∧ Locked out.world := by
  have direct : getDelegatedCodeAddress
      (f.checkpoint.world.state.get f.message.context.caller).code = none := by
    rw [caller, show (f.checkpoint.world.state.get owner).code = ownerCode from installed]
    exact ordinary
  have ready := Lp.flagClear_of_locked recipient locked
  obtain ⟨running, rawOut, _, callbackOut, _, _, entered, run, relocked, _⟩ :=
    PoolManager.GasUnlock.unlock_successfulCallKeepsAt (Qc := Qc) req kind callee notPrecompile
      ready direct (by rw [caller]; exact warm) depth gas width (by
        intro start site access before pathToCall child spawn saved floor bounded
        have address : child.message.context.recipient = owner := caller
        have code : child.message.context.code = ownerCode := by
          change (f.checkpoint.world.state.get f.message.context.caller).code = ownerCode
          rw [caller]
          exact installed
        have static : child.message.context.isStatic = false := by
          change (false || f.message.context.isStatic) = false
          rw [Bool.false_or, req.notStatic]
        have data : child.message.context.calldata = Lp.callbackCalldataWith t x min0 min1 c0 c1 r := by
          dsimp only [child, PoolManager.GasUnlock.callbackChild, callMessage]
          rw [packet]
          exact Lp.callback_calldata t x min0 min1 c0 c1 r
        have world := saved.trans (Lp.unlockedWorld_eq _ recipient)
        obtain ⟨⟨pc, actual, state⟩, entry, atEntry, context, initial⟩ :=
          enter_call_fresh (f := child) rfl rfl (congrArg some address) ownerOrdinary
        change pc = 0 at atEntry
        change actual = child.message.context at context
        subst pc
        subst actual
        rw [world] at initial
        have hot : manager ∈ start.state.accessedAddresses := by
          rw [Frame.enter_run_accessedAddresses before]
          exact managerWarm
        obtain ⟨out, kept, zero⟩ := execute child state address code recipient rfl static rfl rfl
          data world floor PoolManager.GasUnlock.callbackChild_gas_le bounded initial
          (pathToCall.elim fun path => warm_at_child_entry path spawn entry hot)
          ⟨start, site, _, _, before, pathToCall, spawn, entry⟩
        let reply := (0x20 : U256).toBytes ++ (0 : U256).toBytes
        let touched := out.recordTouch child.message.context.block.rules true child.message.context.recipient
        have settled : settle child (.finished reply out) =
            .ok (.success reply out.machine.gasLeft touched.machine.stateGas out.world
              touched.substate touched.trail) :=
          MessageExecution.settle_ok_call child reply out rfl
        exact ⟨_, _, _, _, _, _, _, entry, kept, settled, by rw [recipient]; exact zero⟩)
  refine ⟨running, rawOut, entered, run.mono ?_, ?_⟩
  · intro items recorded
    exact CallView.CallsAre.mono (.cons (fun _ _ h => ⟨h.2.1, h.2.2.1, h.2.2.2.1,
      callbackOut, by rw [relocked]; rfl, h.2.2.2.2⟩) .nil) recorded
  · apply (PoolManager.v4_locked_iff_flag rawOut.world).2
    rw [relocked, recipient, ← unlockKey_word]
    change ((callbackOut.transientStorage.setStorageValue manager
      PoolManager.GasUnlock.unlockKey 0).getD manager .empty).get PoolManager.GasUnlock.unlockKey = 0
    rw [getD_setStorageValue_self]

end Blanc.V4
