import Blanc.Composition.Uniswap.V4.Proof.WithdrawalRun
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalTransferItems

/-!
# Calls of a completed, unsubscribed removal request

The run statements give the exact call list and the block, input, starting world and result
of the three opening calls on a single run. Each currency's take occurs precisely when
its lane of the returned delta is nonzero.
-/

namespace Blanc.V4

open Jaune Blanc.Chain Blanc.Lift Blanc.Lift.UniswapV4
open PositionManager.GasCallback (modifyChild)

/-- A call at an instruction, including calls completed during entry. -/
def Lp.CallAtEither (items : List CallView.Item) (caller : CallContext) (pc : Nat)
    (P : CallView.Call → List CallView.Item → Prop) : Prop :=
  ∃ pre before made inside after post,
    items = pre ++ .step before :: .call made inside after :: post ∧
    before.pc = pc ∧ before.context = caller ∧ made.caller = some caller ∧ P made inside

/-- Locate the take's one transfer at its actual instruction under either entry outcome. -/
theorem Lp.TakeItem.callAt {take : Frame} {R : CallView.Call → List CallView.Item → Prop}
    (listed : Lp.TakeItem take R) {running site : Frame.Running} {e : Except Fault Frame.Exit}
    (entered : enter take = .run running) (t : Frame.Run running (.exit e))
    (path : Frame.Run.Prefix running site) {child : Frame} {pending : Pending} {next : Nat}
    (spawn : step site = .ok (.spawn child pending next)) :
    Lp.CallAtEither (CallView.tried t) site.context site.pc fun made inside =>
      made.message = child.message ∧ CallItemOf child made inside ∧ R made inside := by
  obtain ⟨_, witness, made, inside, after, single, holds⟩ := listed running entered
  cases Frame.Run.exit_unique witness t
  cases Subsingleton.elim witness t
  obtain ⟨caller, message, item, pre, post, atSite⟩ :=
    CallView.callItem_at_site t path spawn single
  exact ⟨pre, site, made, inside, after, post, atSite, rfl, rfl, caller, message, item, holds⟩

/-- The zero-delta request returns, relocks, and makes exactly the listed calls. -/
theorem Lp.withdrawalUntil_zero_runCalls {ctx : CallContext} {s : Frame.State}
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
        (fun removal _ => Lp.ZeroRemovalReturns W ctx.caller t removal) (CallView.tried run) ∧
      Lp.WithdrawalCalls W ctx t 0 0 0 recipient (CallView.calls (CallView.tried run)) := by
  obtain ⟨out, run, size, cleared, locked, unique, opens⟩ :=
    Lp.withdrawalUntil_zero_runReturns t recipient deadline hcode hfork hcd hlive hdl
      hstatic hdepth hrec hlock hlocked hmgr hposm hside quiet flag hfresh hwarm hG within hgas accounting
  obtain ⟨_, keeps, _⟩ :=
    Lp.withdrawalUntil_zero_finishesCountedKeeps t recipient deadline hcode hfork hcd hlive hdl
      hstatic hdepth hrec hlock hlocked hmgr hposm hside quiet flag hfresh hwarm hG within hgas accounting
  exact ⟨out, run, size, cleared, locked, unique, opens, (keeps.calls run).2⟩

/-- The negative-delta request returns, relocks, and makes exactly the listed calls. -/
theorem Lp.withdrawalUntil_negative_runCalls {ctx : CallContext} {s : Frame.State}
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
        (fun removal _ => Lp.RemovalReturns W ctx.caller t x removal) (CallView.tried run) ∧
      Lp.WithdrawalCalls W ctx t x 0 0 recipient (CallView.calls (CallView.tried run)) := by
  obtain ⟨out, run, size, cleared, locked, unique, opens⟩ :=
    Lp.withdrawalUntil_negative_runReturns t x recipient deadline hcode hfork hcd hlive hdl
      hstatic hdepth hrec hlock hlocked hmgr hposm hside hx hpart quiet flag hfresh hwarm hG within hgas accounting
  obtain ⟨_, keeps, _⟩ :=
    Lp.withdrawalUntil_negative_finishesCountedKeeps t x recipient deadline hcode hfork hcd hlive hdl
      hstatic hdepth hrec hlock hlocked hmgr hposm hside hx hpart quiet flag hfresh hwarm hG within hgas accounting
  exact ⟨out, run, size, cleared, locked, unique, opens, (keeps.calls run).2⟩

end Blanc.V4
