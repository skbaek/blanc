import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExactRun
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalCallList

/-!
# The funded run of a withdrawal request

The request walk with the callback's own calls read as funded rows (`Lp.WithdrawalFundedCalls`)
instead of the floorless `Lp.WithdrawalCalls`, and the removal it opens read as
`Lp.RemovalExact`, both on the one run of the request's frame. The callback's finish at the
actual modification site is a premise in the shape `Lp.pair_finishRemoval` concludes.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (modifyChild)
open PositionManager.GasToCall (managerWord)

/-- A callback of a withdrawal request at its `modifyLiquidity` site, as the request walk reaches
it: the callback frame's context and grant, the prefix of its run to the site, and the spawned
modification child, entered from the callback's world. By itself this does not pin the callback
down (its grant ranges over a window); with `Lp.ActualCallback` it is the callback the request's frame actually spawns. -/
def Lp.NegativeRemovalSite (W : World) (ctx : CallContext) (G : Nat) (t : U256) (x min0 min1 : Nat)
    (recipient : Address) (callback : Frame) (state : Frame.State) (site : Frame.Running)
    (access : Nat) (o : Address := Posm.addr) (ownerCode : ByteArray := Posm.code) : Prop :=
  let C := callback.message.context
  let before := Lp.callbackWorld W ctx.caller o
  C.recipient = o ∧ C.code = ownerCode ∧ C.caller = manager ∧ C.value = 0 ∧
  C.isStatic = false ∧ C.depthLeft = ctx.depthLeft - 2 ∧ C.block = ctx.block ∧
  C.calldata = Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient ∧
  callback.checkpoint.world = before ∧
  except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas ∧
  callback.message.gas ≤ G ∧ Sh before state [] Memory.empty callback.message.gas 0 ∧
  Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) ∧ site.pc = 0x5791 ∧ site.context = C ∧
  callback.message.gas - 21371 ≤ site.state.machine.gasLeft ∧ site.state.machine.gasLeft ≤ G ∧
  access ≤ 100 ∧
  step site = .ok (.spawn (modifyChild site.context before site.state
    (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access) ⟨.call 0x240 64, false⟩ 0x5792) ∧
  (modifyChild site.context before site.state (Lp.valsWith W ctx.caller t x min0 min1)
    site.state.machine.gasLeft access).checkpoint.world = before

/-- **The funded, exact run of a removal of a positive amount.** The request's frame has one
run. On it the removal it opens returned as `Lp.RemovalExact` says, and the callback's own calls
are funded rows: the take grants and the second arm's checkpoint property recorded by the callback
finish at the actual modification site (`funded`, the shape `Lp.pair_finishRemoval`
concludes). `core` supplies the removal's accounting conditions with no condition on the tail. -/
theorem Lp.withdrawalUntil_negative_fundedExact {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} {F P : World → Prop} (t : U256) (x : Nat) (recipient : Address)
    (deadline : Nat) {min0 min1 g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalWith W t x deadline min0 min1 recipient)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t)) (apart : Lp.WordsApart W t)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} {T0 : Nat} (within : Lp.ModifyWithin W ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1) ≤ G)
    (core : ∀ callback state site access,
      Lp.NegativeRemovalSite W ctx G t x min0 min1 recipient callback state site access →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      Lp.NegativeModifyCore W ctx.caller t x min0 min1 site access fun _ _ _ _ => True)
    (funded : ∀ callback state site access,
      Lp.NegativeRemovalSite W ctx G t x min0 min1 recipient callback state site access →
      Lp.ActualCallback ⟨0, ctx, s⟩ callback state →
      ∃ out, RunKeeps site (.ok (.finished ((0x20 : U256).toBytes ++ (0 : U256).toBytes) out))
        (Lp.WithdrawalFundedCalls F P g0 d0 g1 d1 W ctx.caller t x min0 min1 recipient) ∧
        (out.world.transientStorage.getD managerWord.toAddress .empty).get
          PoolManager.countSlotU256 = 0) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      Lp.RemovalOpensThen W ctx t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient
        (fun removal _ => Lp.RemovalExact W t x removal) (CallView.tried run) ∧
      Lp.WithdrawalEnvelopeCalls ctx (Lp.WithdrawalFundedCalls F P g0 d0 g1 d1 W ctx.caller t x min0 min1 recipient)
        (CallView.calls (CallView.tried run)) := by
  obtain ⟨outerMinimum, floorBound, _⟩ := within.floor_bounds hgas
  have prefixM := within.1
  have floorBound' :
      21471 + M + (841 + (650 + Lp.pairNeed (Lp.poolKey W t).currency0 T0 g0 g1)) ≤
        except64th (except64th (G - 4258) - 1190) := by
    exact floorBound
  have callbackMinimum : 21471 ≤ except64th (except64th (G - 4258) - 1190) := by omega
  have keeps : ∃ out, RunKeeps ⟨0, ctx, s⟩ (.ok (.finished [] out))
      (Lp.WithdrawalEnvelopeCalls ctx (Lp.WithdrawalFundedCalls F P g0 d0 g1 d1 W ctx.caller t x min0 min1 recipient)) ∧
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world := by
    refine Exists.imp (fun _ h => ⟨h.1.mono fun L hL => CallView.CallsAre.mono
        (.cons (fun _ _ ⟨a1, a2, a3, inner⟩ => ⟨a1, a2, a3, CallView.CallsAre.mono
          (.cons (fun _ _ ⟨b1, b2, b3, _, _, q⟩ => ⟨b1, b2, b3, q⟩) .nil) inner⟩) .nil) hL, h.2⟩)
      (Lp.withdrawalUntil_finishesWithCallbackKeepsTo
        (Qc := fun _ => Lp.WithdrawalFundedCalls F P g0 d0 g1 d1 W ctx.caller t x min0 min1 recipient) W t x
        recipient deadline hcode hfork hcd hlive hdl hstatic (by omega) hrec hlock hlocked hmgr hposm hfresh hwarm
        outerMinimum (by omega) ?_)
    intro callback state rec code caller value static depth block packet saved callbackFloor
      callbackLe width fresh mgrWarm actual
    have cbFork : callback.message.context.block.fork ∈ managerForks := by rwa [block]
    have cbMin : 21471 ≤ callback.message.gas := callbackMinimum.trans callbackFloor
    obtain ⟨site, callbackWalk, atCall, context, siteLo, siteHi, child, pending, _, spawned,
        _, _, _, _, _, _, _, _, _, _, _, childWorld, _, _, _, _, _, access, accessBound, modeled, pendingEq⟩ :=
      Lp.callback_opens_modify (W := W) ctx.caller t x (Lp.currency W t 0) (Lp.currency W t 1) recipient
        code cbFork packet value (by omega) rec caller hside hpart hmgr fresh mgrWarm cbMin width
    have model : child = modifyChild site.context (Lp.callbackWorld W ctx.caller) site.state
        (Lp.valsWith W ctx.caller t x min0 min1) site.state.machine.gasLeft access := by
      simpa only [context] using modeled
    rw [model, pendingEq] at spawned
    rw [model] at childWorld
    obtain ⟨out, tail, countZero⟩ := funded callback state site access
      ⟨rec, code, caller, value, static, depth, block, packet, saved, callbackFloor, callbackLe, fresh,
        callbackWalk.map Subtype.val, atCall, context, siteLo, siteHi.trans callbackLe, accessBound,
        spawned, childWorld⟩ actual
    obtain ⟨walk⟩ := callbackWalk
    exact ⟨out, RunKeeps.prefix walk tail, by simpa only [managerWord_toAddress] using countZero⟩
  obtain ⟨out, ⟨run, calls⟩, size, cleared, locked⟩ := keeps
  have hg : 32744 ≤ G := by
    have floor := (within.floor_bounds hgas).1
    omega
  refine ⟨out, run, size, cleared, locked, ?_, calls⟩
  refine Lp.withdrawalUntil_tried_opensThenActual _ W t x recipient deadline hcode hfork hcd hlive hdl
    hstatic (by omega) hrec hlock hlocked hmgr hposm hside hpart hfresh hwarm hg (by omega) ?_ run
  intro callback state site access cr raw C before child rec code caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
    childFloor childCaller childRec childPacket childWorld entered c actual
  have accounting := core callback state site access ⟨rec, code, caller, value, static, depth, block,
    packet, saved, callbackFloor, callbackLe, fresh, walk, atCall, context, siteLo, siteHi, accessBound,
    spawned, childWorld⟩ actual
  have request : PositionManager.GasCallback.Req site.context (Lp.valsWith W ctx.caller t x min0 min1) := by
    rw [context]
    exact Lp.callback_reqWith W ctx.caller t x min0 min1 _ _ recipient code (by rw [block]; exact hfork) packet
      value caller
  have sitePacket : site.context.calldata =
      Lp.callbackCalldataWith t x min0 min1 (Lp.currency W t 0) (Lp.currency W t 1) recipient := by
    rw [context]
    exact packet
  have enough : M ≤ child.message.gas := (Lp.removalGrant within hgas callbackFloor).trans childFloor
  have kept := Lp.callback_negativeModify_settleKeepAt hx hmgr quiet (by rw [context]; exact static)
    sitePacket request childCaller childRec childPacket childWorld spawned within.1 enough (within.budget childCaller childRec childPacket childWorld)
    (Lp.NegativeModifyCore.exact hx apart sitePacket childCaller childRec childPacket childWorld
      accounting)
  unfold Lp.NegativeModifyCore at kept
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tl⟩ := kept
  obtain ⟨delta, fees, _, receipt, _, _, _, _, _, _, _, _, _, ⟨exactly, tie, _⟩, _⟩ := tl
  obtain ⟨_, cred0, cred1, _, running, out', G', meter, sub, trail, entered', ⟨modRun⟩, settled, _⟩ :=
    receipt
  cases entered.symm.trans entered'
  cases Frame.Run.exit_unique c modRun
  exact ⟨delta, fees, _, meter, _, sub, trail, settled, exactly, tie delta cred0 cred1⟩

end Blanc.V4
