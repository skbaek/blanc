import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExact
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalExactZero
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRun

/-!
# The run of a withdrawal: what its removal returned, exactly

`WithdrawalRun.lean` shows that every run of a withdrawal request's frame tried the manager's
`modifyLiquidity` and what that call returned in the walk's own words (`Lp.RemovalReturns`). This
module says the same of the removal call in the statements' vocabulary (`Lp.RemovalExact`): the
call succeeded, returning two words `delta` and `fees`; in the world it returned in, the token's
position is as `Lp.RemovedExactly` says (liquidity `x` less, checkpoints at the fee growth inside
the range, the two credits what the token is owed); and each half of the returned `delta` is what
the token is owed on its side.

For the amount `0` the removal's result is the walk's own (`Lp.ZeroModifyReturns`), read by
`Lp.ZeroModifyContinuation.exact`. For a positive amount the tie of `delta` goes through the
settlement receipt of `Lp.callback_negativeModify_settleKeep`: the receipt's two credit words are
the halves of the word returned, and `Lp.NegativeModifyCore.exact` reads those two words as
`Lp.owed`. The receipt does not say which word `fees` is, so for a positive amount the returned
`fees` is left untied here.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open Blanc.Lift.UniswapV4.PositionManager.GasCallback (modifyChild)

/-- **What the removal call of a withdrawal returned**, for the token `t` and the amount `x`
against the world `W` the withdrawal starts from: a success with the two words `delta`, `fees`, in
a world where the position is as `Lp.RemovedExactly` says, and `delta`'s two halves are what the
token is owed on each side. -/
def Lp.RemovalExact (W : World) (t : U256) (x : Nat) (removal : CallView.Call) : Prop :=
  ∃ delta fees : U256, ∃ gas meter after sub trail,
    removal.result = .ok (.success (delta.toBytes ++ fees.toBytes) gas meter after sub trail) ∧
    Lp.RemovedExactly W t x after ∧
    ∀ i : Fin 2, balanceDeltaPart delta.toNat i = (Lp.owed W t x i : Int)

/-- The gas floor of a withdrawal with no subscriber grants the removal call what its walk needs. -/
theorem Lp.removalGrant {W : World} {a o : Address} {t : U256} {x M P G g : Nat}
    (within : Lp.ModifyWithin W a t x M o)
    (hgas : Lp.withdrawGasFloorAt M P ≤ G)
    (callbackFloor : except64th (except64th (G - 4258) - 1190) ≤ g)
    (pair : 4280 ≤ P := by
      first | with_reducible exact Lp.pairNeed_ge _ _ _ _ | with_reducible exact Lp.takePairBodyGas_ge _ _) :
    M ≤ except64th (g - 21471) :=
  (within.floor_bounds hgas pair).2.2.trans (except64th_mono (Nat.sub_le_sub_right callbackFloor 21471))

/-- **The run of a removal of a positive amount, and what the removal returned, exactly** (P2 on
the unsubscribed path, `x > 0`). As `Lp.withdrawalUntil_negative_runReturns`, with the removal's
words apart (`Lp.WordsApart`): the removal call of `Lp.RemovalOpens` returned as `Lp.RemovalExact`
says. -/
theorem Lp.withdrawalUntil_negative_runExact {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (x : Nat) (recipient : Address)
    (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t x recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (hx : 0 < x) (hpart : x ≤ Lp.liquidity W t)
    (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t x).info = 0)
    (apart : Lp.WordsApart W t)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t x M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t x) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.NegativeModifyContinuation W ctx.caller t x site access g0 g1 d0 d1) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      (∀ e, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit e)) → e = .ok (.finished [] out)) ∧
      Lp.RemovalOpensThen W ctx t x 0 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient
        (fun removal _ => Lp.RemovalExact W t x removal) (CallView.tried run) := by
  obtain ⟨out, ⟨run⟩, size, cleared, locked⟩ :=
    Lp.withdrawalUntil_negative_finishesCounted t x recipient deadline hcode hfork hcd hlive hdl
      hstatic hdepth hrec hlock hlocked hmgr hposm hside hx hpart quiet flag hfresh hwarm hG within hgas accounting
  have hg : 32744 ≤ G := by
    have floor := (within.floor_bounds hgas).1
    omega
  refine ⟨out, run, size, cleared, locked, fun e ⟨other⟩ => Frame.Run.exit_unique other run, ?_⟩
  refine Lp.withdrawalUntil_tried_opensThen _ W t x recipient deadline hcode hfork hcd hlive hdl
    hstatic (by omega) hrec hlock hlocked hmgr hposm hside hpart hfresh hwarm hg (by omega) ?_ run
  intro callback state site access cr raw C before child rec code caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
    childFloor childCaller childRec childPacket childWorld entered c
  have core := accounting callback state site access rec code caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
  have request : PositionManager.GasCallback.Req site.context (Lp.vals W ctx.caller t x) := by
    rw [context]
    exact Lp.callback_req W ctx.caller t x _ _ recipient code (by rw [block]; exact hfork) packet
      value caller
  have sitePacket : site.context.calldata =
      Lp.callbackCalldata t x (Lp.currency W t 0) (Lp.currency W t 1) recipient := by
    rw [context]
    exact packet
  have enough : M ≤ child.message.gas := (Lp.removalGrant within hgas callbackFloor).trans childFloor
  have kept := Lp.callback_negativeModify_settleKeepAt hx hmgr quiet (by rw [context]; exact static)
    sitePacket request childCaller childRec childPacket childWorld spawned within.1 enough
    (within.budget childCaller childRec childPacket childWorld)
    (Lp.NegativeModifyCore.exact hx apart sitePacket childCaller childRec childPacket childWorld
      core)
  unfold Lp.NegativeModifyCore at kept
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tl⟩ := kept
  obtain ⟨delta, fees, _, receipt, _, _, _, _, _, _, _, _, _, ⟨exactly, tie, _⟩, _⟩ := tl
  obtain ⟨_, cred0, cred1, _, running, out', G', meter, sub, trail, entered', ⟨modRun⟩, settled, _⟩ :=
    receipt
  cases entered.symm.trans entered'
  cases Frame.Run.exit_unique c modRun
  exact ⟨delta, fees, _, meter, _, sub, trail, settled, exactly, tie delta cred0 cred1⟩

/-- **The run of a zero-amount removal, and what the removal returned, exactly** (P2 on the
unsubscribed path, `x = 0`). As `Lp.withdrawalUntil_zero_runReturns`, with the removal's words
apart (`Lp.WordsApart`): the removal call of `Lp.RemovalOpens` returned as `Lp.RemovalExact` says
for the amount `0`. -/
theorem Lp.withdrawalUntil_zero_runExact {ctx : CallContext} {s : Frame.State}
    {G : Nat} {W : World} (t : U256) (recipient : Address)
    (deadline : Nat) {g0 g1 d0 d1 : Nat}
    (hcode : ctx.code = Posm.code) (hfork : ctx.block.fork ∈ managerForks)
    (hcd : ctx.calldata = Lp.withdrawalUntil W t 0 recipient deadline)
    (hlive : ctx.block.timestamp.toNat ≤ deadline) (hdl : deadline < 2 ^ 256)
    (hstatic : ctx.isStatic = false)
    (hdepth : 4 + max d0 d1 ≤ ctx.depthLeft) (hrec : ctx.recipient = Posm.addr)
    (hlock : Lp.NoRequest W) (hlocked : Locked W)
    (hmgr : W.state.getCode manager = managerCode) (hposm : W.state.getCode Posm.addr = Posm.code)
    (hside : Lp.ApprovedOrOwner W ctx.caller t) (quiet : Lp.NoRemovalHook (Lp.poolKey W t))
    (flag : U256.and 0xff (Lp.vals W ctx.caller t 0).info = 0)
    (apart : Lp.WordsApart W t)
    (hfresh : Sh W s [] Memory.empty G 0) (hwarm : Posm.addr ∈ s.accessedAddresses) (hG : G + 351900 < 2 ^ 256)
    {M : Nat} (within : Lp.ModifyWithin W ctx.caller t 0 M)
    (hgas : Lp.withdrawGasFloorAt M (PositionManager.GasCallback.takePairBodyGas g0 g1) ≤ G)
    (accounting : ∀ (callback : Frame) (state : Frame.State) (site : Frame.Running) (access : Nat),
      let C := callback.message.context
      let before := Lp.callbackWorld W ctx.caller
      C.recipient = Posm.addr → C.code = Posm.code → C.caller = manager → C.value = 0 →
      C.isStatic = false → C.depthLeft = ctx.depthLeft - 2 → C.block = ctx.block →
      C.calldata = Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient →
      callback.checkpoint.world = before →
      except64th (except64th (G - 4258) - 1190) ≤ callback.message.gas →
      callback.message.gas ≤ G →
      Sh before state [] Memory.empty callback.message.gas 0 →
      Nonempty (Frame.Run.Prefix ⟨0, C, state⟩ site) → site.pc = 0x5791 →
      site.context = C →
      callback.message.gas - 21371 ≤ site.state.machine.gasLeft →
      site.state.machine.gasLeft ≤ G →
      access ≤ 100 →
      step site = .ok (.spawn (modifyChild site.context before site.state
        (Lp.vals W ctx.caller t 0) site.state.machine.gasLeft access)
        ⟨.call 0x240 64, false⟩ 0x5792) →
      Lp.ZeroModifyContinuation W ctx.caller t site access g0 g1 d0 d1) :
    ∃ out, ∃ run : Frame.Run ⟨0, ctx, s⟩ (.exit (.ok (.finished [] out))),
      out.machine.memory.size = 832 ∧ PositionManager.GasToCall.lockWord out.world ctx = 0 ∧
      Locked out.world ∧
      (∀ e, Nonempty (Frame.Run ⟨0, ctx, s⟩ (.exit e)) → e = .ok (.finished [] out)) ∧
      Lp.RemovalOpensThen W ctx t 0 0 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient
        (fun removal _ => Lp.RemovalExact W t 0 removal) (CallView.tried run) := by
  obtain ⟨out, ⟨run⟩, size, cleared, locked⟩ :=
    Lp.withdrawalUntil_zero_finishesCounted t recipient deadline hcode hfork hcd hlive hdl hstatic
      hdepth hrec hlock hlocked hmgr hposm hside quiet flag hfresh hwarm hG within hgas accounting
  have hg : 32744 ≤ G := by
    have floor := (within.floor_bounds hgas).1
    omega
  refine ⟨out, run, size, cleared, locked, fun e ⟨other⟩ => Frame.Run.exit_unique other run, ?_⟩
  refine Lp.withdrawalUntil_tried_opensThen _ W t 0 recipient deadline hcode hfork hcd hlive hdl
    hstatic (by omega) hrec hlock hlocked hmgr hposm hside (Nat.zero_le _) hfresh hwarm hg (by omega) ?_
    run
  intro callback state site access cr raw C before child rec code caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
    childFloor childCaller childRec childPacket childWorld entered c
  have inputs := accounting callback state site access rec code caller value static depth block
    packet saved callbackFloor callbackLe fresh walk atCall context siteLo siteHi accessBound spawned
  have request : PositionManager.GasCallback.Req site.context (Lp.vals W ctx.caller t 0) := by
    rw [context]
    exact Lp.callback_req W ctx.caller t 0 _ _ recipient code (by rw [block]; exact hfork) packet
      value caller
  have sitePacket : site.context.calldata =
      Lp.callbackCalldata t 0 (Lp.currency W t 0) (Lp.currency W t 1) recipient := by
    rw [context]
    exact packet
  obtain ⟨delta, fees, gas, meter, after, sub, trail, res, exactly, tie, _⟩ :=
    Lp.ZeroModifyContinuation.exact apart sitePacket childCaller childRec childPacket childWorld
      inputs (Lp.zeroModify_returns hmgr quiet within hgas callbackFloor (by rw [context]; exact static)
        sitePacket request childFloor childCaller childRec childPacket childWorld inputs entered c)
  exact ⟨delta, fees, gas, meter, after, sub, trail, res, exactly, tie⟩

end Blanc.V4
