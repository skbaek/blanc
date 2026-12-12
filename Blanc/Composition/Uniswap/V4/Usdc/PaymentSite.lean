import Blanc.Chain.TriedCallSites
import Blanc.Chain.CodeHistoryRoute
import Blanc.Uniswap.V4.Proof.F7BeforeHook
import Blanc.Uniswap.V4.Proof.FeeAccrualCallBooks
import Blanc.Composition.Uniswap.V4.Proof.WithdrawalEntryGas
import Blanc.Composition.Uniswap.V4.Usdc.PaymentAnswer
import Blanc.Composition.Uniswap.V4.Usdc.ProxyCarry

/-! # The transfer call in the transaction's execution

The sending frame runs the manager. Its call sites either suppress precompiles
or select the recipient's code address. In either case the zero-value payment
enters the bytecode, even if the surrounding withdrawal reverts.
-/

namespace Blanc.V4.Usdc.Payment

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline Blanc.V4.Proof

variable {F x : Frame.Run.Node} {r : Address} {amount : U256} {f : Frame}
    {made : Call} {inside : List Item} {after : World}

structure Site (F : Frame.Run.Node) : Prop where
  facts : FrameEntryFacts F
  recent : F.start.context.block.fork ∈ managerForks
  proxy : F.start.state.world.state.getCode usdc = Blanc.Lift.Usdc.Proxy.code

theorem Site.child {p : Pending} {pc : Nat} {cr : Frame.Running} {out : Except Fault Frame.Exit}
    (run : Frame.Run cr (.exit out)) (site : Site F) (mem : x ∈ Frame.Run.spine F.run)
    (stepAt : step x.start = .ok (.spawn f p pc)) (entry : enter f = .run cr) :
    Site ⟨cr, out, run⟩ := by
  have code := (spine_keep_code F.run ProxyCarry.code_size_ne site.proxy).1 _ mem
  obtain ⟨_, msg⟩ := step_spawn_message stepAt
  refine ⟨site.facts.childAt mem run stepAt entry, ?_, ?_⟩
  · change cr.context.block.fork ∈ managerForks
    rw [Frame.enter_run_context entry, (MessageOp.step_spawn_context msg).1, spine_context F.run x mem]
    exact site.recent
  · have size : (x.start.state.world.state.get usdc).code.size ≠ 0 := by
      change (x.start.state.world.state.getCode usdc).size ≠ 0
      rw [code]
      exact ProxyCarry.code_size_ne
    change (cr.state.world.state.get usdc).code = _
    rw [(enter_code stepAt size).1 cr entry]
    exact code

private theorem enters {f : Frame} (kind : f.message.kind = .call)
    (zero : f.message.context.value = 0) (who : f.message.context.recipient = usdc)
    (recent : f.message.context.block.fork ∈ managerForks)
    (route : f.message.disablePrecompiles = false →
      f.message.codeAddress = some f.message.context.recipient) :
    enter f = .run (Frame.entered f f.startState f.checkpoint.world) := by
  cases h : f.message.disablePrecompiles with
  | false => exact enter_call kind zero ((route h).trans (congrArg some who)) (usdc_ordinary _ recent)
  | true =>
    refine MessageExecution.enterWith_eq_run_of_disablePrecompiles _ _ _ ?_ h
    have hw : f.enteredWorld = f.checkpoint.world := by unfold Frame.enteredWorld; rw [kind]
    have hn : ¬ (f.message.transfersValue ∧ f.message.context.value ≠ 0) := fun k => k.2 zero
    unfold Message.transfer
    rw [hw, ite_eq_right hn]

theorem Site.payment (site : Site F) (mem : Item.call made inside after ∈ everywhere (tried F.run))
    (pay : IsManagerCall (.transfer usdc r amount) made) :
    ∃ f : Frame, CallItemOf f made inside ∧ f.message = made.message ∧
      enter f = .run (Frame.entered f f.startState f.checkpoint.world) ∧
      f.message.context.block.fork ∈ managerForks ∧
      f.message.context.code = Blanc.Lift.Usdc.Proxy.code ∧ f.message.gas + 4000 < 2 ^ 256 := by
  obtain ⟨G, x, sp, frm, pos, spawn, sender, msg, item⟩ :=
    tried_call_item (P := Site) Site.child F site _ _ _ mem
  obtain ⟨⟨ctx, caller, here, _, kind⟩, ⟨_, who⟩, _, _, zero, _⟩ := pay
  rw [msg] at kind who zero
  have atSite : x.start.context.recipient = manager := by rw [Option.some.inj (sender.symm.trans caller), here]
  have atFrame : G.start.context.recipient = manager := by rw [← spine_context G.run x pos, atSite]
  have runs : ManagerFrame G := ⟨beq_iff_eq.mpr atFrame, frm.facts.executes atFrame,
    frm.facts.entered, frm.facts.noStateGas⟩
  obtain ⟨p, pc, hs⟩ := nodeSpawn_step spawn
  obtain ⟨_, op⟩ := step_spawn_message hs
  have recent : sp.child.message.context.block.fork ∈ managerForks := by
    rw [(MessageOp.step_spawn_context op).1, spine_context G.run x pos]
    exact frm.recent
  have entry := enters kind zero who recent (managerFrame_spawn_route runs pos spawn)
  refine ⟨sp.child, item, msg.symm, entry, recent, ?_, ?_⟩
  · have legacy : x.start.context.block.rules.stateGas = none := by
      rw [spine_context G.run x pos]
      exact frm.facts.noStateGas
    have diff : x.start.context.recipient ≠ usdc := by rw [atSite]; decide +kernel
    exact spawn_code_at_recipient hs legacy who ProxyCarry.code_size_ne
      ((spine_keep_code G.run ProxyCarry.code_size_ne frm.proxy).1 _ pos)
      ProxyCarry.code_not_designator (fun h => (diff h).elim) (fun h => (diff h).elim)
  · rcases item with ⟨_, done, _⟩ | ⟨_, cr, raw, run, ok, _⟩
    · rw [entry] at done
      cases done
    rw [entry] at ok
    cases ok
    have small : sp.child.message.gas < 2 ^ 63 :=
      (frm.facts.childAt pos run hs entry).entered.gasLeft_lt
    omega

end Blanc.V4.Usdc.Payment
