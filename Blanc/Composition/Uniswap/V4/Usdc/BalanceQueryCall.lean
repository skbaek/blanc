import Blanc.Uniswap.V4.Proof.F7BeforeHook
import Blanc.Composition.Uniswap.V4.Usdc.BalanceQueryRoute
import Blanc.Composition.Uniswap.V4.Usdc.BalanceQueryRule
import Blanc.Composition.Uniswap.V4.Usdc.TraceRoute
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderConductCall

/-! # Balance answers at individual calls to the USDC proxy -/

namespace Blanc.V4.Usdc.BalanceQuery

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.V4.Headline Blanc.V4.Proof
open ProxySuccess ProxyWalk Trace

private theorem querySite {made : Call} {ctx : CallContext}
    (site : made.caller = some ctx) (query : IsBalanceQueryBy manager usdc made) :
    ctx.recipient ≠ usdc := by
  obtain ⟨caller, recorded, runs, _⟩ := query
  rw [Option.some.inj (site.symm.trans recorded), show caller.recipient = manager from beq_iff_eq.mp runs]
  decide +kernel

/-- A retained query that entered the interpreter reads the manager's USDC balance at its own
entry. Failed calls do not supply a decoded answer. -/
theorem ranAt {F : Frame.Run.Node} {i : Nat} (c : RanAt F i) (frm : Routed F)
    (wired : UsdcWired c.cr.state.world) (nonadmin : c.cr.context.caller ≠ usdcAdmin)
    (notPrecompile : ¬ c.cr.context.block.rules.isPrecompile usdcImpl) :
    BalanceAnsweredTruly usdcBook c.made := by
  apply rule7 (codes := mainnetCodes) (fork := c.cr.context.block.fork) rfl
  intro query out left meter world sub trail success
  have other := querySite (ctx := c.r.context) rfl query
  obtain ⟨_, _, _, kind, recipient, selected, _⟩ := query
  have childContext := Frame.enter_run_context c.entered
  have who : c.cr.context.recipient = usdc := (congrArg CallContext.recipient childContext).trans recipient
  have siteContext : c.r.context = F.start.context := spine_context F.run c.node c.node_mem
  have legacy : c.r.context.block.rules.stateGas = none := by rw [siteContext]; exact frm.legacy
  have code := spawn_call_code_at_recipient c.stepped legacy recipient kind
    (frm.codes.spine c.node_mem).proxy ProxyCarry.code_not_designator
    (fun h => (other h).elim) (fun h => (other h).elim)
  have hcode : c.cr.context.code = Blanc.Lift.Usdc.Proxy.code :=
    (congrArg CallContext.code childContext).trans code
  obtain ⟨pre, _, _⟩ := (Frame.Run.Node.prefix_iff_mem_spine F c.node).mpr c.node_mem
  have entered := step_spawn_enter_entered c.stepped c.entered (pre.gasMeasure_le.trans_lt frm.fresh.gas)
  obtain ⟨_, msg⟩ := step_spawn_message c.stepped
  have rules : c.cr.context.block.rules.stateGas = none := by
    rw [childContext, (MessageOp.step_spawn_context msg).1]
    exact legacy
  have notAdmin : NotAdmin c.childNode := by
    change c.cr.context.caller.toU256 ≠ admW c.cr.context c.cr.state.world &&& mask160
    have admin : admW c.cr.context c.cr.state.world &&& mask160 = usdcAdmin.toU256 :=
      adminWord (F := c.childNode) who wired
    rw [admin]
    exact fun same => nonadmin (by simpa only [toAddress_toU256] using congrArg U256.toAddress same)
  have selector : calldataSelector c.cr.context.calldata = selBalanceOf := by
    rw [childContext]
    exact selected
  have selectorWord : selW c.cr.context = 0x70a08231 := by
    have tag : selBalanceOf = 0x70a08231 := by decide +kernel
    exact UpgraderConduct.selector_eq (by decide) (selector.trans tag)
  have settled : Frame.settlementCommits c.f c.raw = true := by
    rw [← succeeded_bind_settle]
    change succeeded c.made.result = true
    rw [success]
    rfl
  have committed := Frame.finished_of_settlementCommits settled
  have target := implementationWord (F := c.childNode) who wired
  have codes := frm.codes.child c
  obtain ⟨G, frame, data, balance, reply⟩ := proxy_route (F := c.childNode) hcode who entered
    committed notAdmin selectorWord selector target codes.impl codes.checker rules notPrecompile
  obtain ⟨bytes, finalState, raw⟩ := rawFinished_form committed
  change (c.raw >>= settle c.f) = _ at success
  rw [raw] at success
  change settle c.f (.finished bytes finalState) = _ at success
  rw [MessageExecution.settle_ok_call _ _ _ kind] at success
  have output : bytes = out := Except.ok.inj (congrArg (fun r => r.map Frame.Result.output) success)
  change c.raw.map Frame.Exit.output = _ at reply
  rw [raw] at reply
  exact ⟨G, frame, data.trans (congrArg CallContext.calldata childContext), balance,
    reply.symm.trans (congrArg Except.ok output)⟩

/-- A query that finishes at entry has no decodable answer. A successful immediate entry at the
recipient would require an address in the native precompile range. -/
theorem doneAt {F : Frame.Run.Node} {i : Nat} (c : DoneAt F i)
    (legacy : F.start.context.block.rules.stateGas = none) :
    BalanceAnsweredTruly usdcBook ⟨some c.r.context, c.f.message, false, c.f.enteredWorld, c.result⟩ := by
  intro query word decoded
  change IsBalanceQueryBy manager usdc _ at query
  have other := querySite (ctx := c.r.context) rfl query
  obtain ⟨_, _, _, kind, recipient, _, _⟩ := query
  let site : Frame.Run.Node := ⟨c.r, c.out, .callDone c.stepped c.entered c.returned c.rest⟩
  have mem : site ∈ Frame.Run.spine F.run := List.mem_of_getElem? c.onSpine
  have rules : c.r.context.block.rules.stateGas = none := by
    rw [show c.r.context = F.start.context from spine_context F.run site mem]
    exact legacy
  have route : c.f.message.disablePrecompiles = false →
      c.f.message.codeAddress = some c.f.message.context.recipient := by
    obtain ⟨op, hop, msg⟩ := spawn_opcode c.stepped
    cases op with
    | call => exact call_spawn_codeAddress rules msg
    | staticcall => exact staticcall_spawn_codeAddress rules msg
    | delegatecall => exact (other ((delegatecall_spawn_recipient rules msg).symm.trans recipient)).elim
    | callcode =>
      have inherited := (delegate_spawn_route c.stepped rules (.inr hop)).1
      exact (other (inherited.symm.trans recipient)).elim
    | create =>
      have created := message_create_kind c.r.context c.r.state
      rw [msg] at created
      cases created.symm.trans kind
    | create2 =>
      have created := message_create2_kind c.r.context c.r.state
      rw [msg] at created
      cases created.symm.trans kind
  change decodedWord? c.result = some word at decoded
  cases result : c.result with
  | error => rw [result] at decoded; cases decoded
  | ok res =>
    have small := enter_done_small route (result ▸ c.entered)
    rw [recipient] at small
    exact ((by decide +kernel : ¬ usdc.toU256.toNat < 0x200) small).elim

end Blanc.V4.Usdc.BalanceQuery
