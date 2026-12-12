import Blanc.Chain.VisitNodes
import Blanc.Chain.CodelessCaller
import Blanc.Chain.PlainKept
import Blanc.Uniswap.V4.Proof.ManagerRejectsValidation
import Blanc.Composition.Uniswap.V4.Usdc.BookHistory

/-! # What a grant from the manager would require

At a call from USDC to the manager, CALLCODE and DELEGATECALL cannot
change the storage address to the manager's. A direct call cannot run
a precompile there. Empty code returns no data, and the manager runtime
rejects the validation selector. -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.Chain.PlaceCarry Blanc.V4.Headline Blanc.V4.Proof

variable {F T : Frame.Run.Node}

/-- An empty account or the deployed manager at a validation call. -/
def ManagerAtQuery (n : Frame.Run.Node) : Prop :=
  n.start.context.code.size = 0 ∨ ManagerFrame n ∧ FrameSized n

theorem not_approved_of_noStateGas (inside : VisitIn T F) (entered : F.start.Entered)
    (scope : F.start.context.block.rules.stateGas = none)
    (code : ∀ n ∈ Frame.Run.rawNodes T.run, n.start.Entered →
      n.start.context.recipient = manager →
      calldataSelector n.start.context.calldata = selIsValidSignature → ManagerAtQuery n) :
    ¬ Approved1271 F manager := by
  rintro ⟨c, hc, site, kind, -, recipient, selector, out, gas, sg, w, sub, trail, result, len, -⟩
  cases ran : c.ran with
  | none =>
    have done := (Frame.Run.calls_ran_eq_none_iff hc).mp ran
    rw [result] at done
    have hn : c.site.node.start.context.block.rules.stateGas = none := by
      rw [Frame.Run.visits_block F.run (Frame.Run.calls_site_mem hc)]
      exact scope
    obtain ⟨p, pc, step⟩ := Frame.Run.calls_step_spawn hc
    have diff : c.child.message.context.recipient ≠ c.site.node.start.context.recipient := by
      rw [recipient, show c.site.node.start.context.recipient = usdc from beq_iff_eq.mp site]
      decide +kernel
    have route : c.child.message.disablePrecompiles = false →
        c.child.message.codeAddress = some c.child.message.context.recipient := by
      obtain ⟨op, hop, sp⟩ := spawn_opcode step
      cases op with
      | call => exact call_spawn_codeAddress hn sp
      | staticcall => exact staticcall_spawn_codeAddress hn sp
      | callcode => exact (diff (delegate_spawn_route step hn (.inr hop)).1).elim
      | delegatecall => exact (diff (delegate_spawn_route step hn (.inl hop)).1).elim
      | create =>
        have hk := message_create_kind c.site.node.start.context c.site.node.start.state
        rw [sp] at hk
        cases hk.symm.trans kind
      | create2 =>
        have hk := message_create2_kind c.site.node.start.context c.site.node.start.state
        rw [sp] at hk
        cases hk.symm.trans kind
    have small := enter_done_small route done
    rw [recipient] at small
    exact absurd small (by decide +kernel)
  | some n =>
    obtain ⟨run, reply⟩ := Frame.Run.calls_ran_eq_some hc ran
    have context := Frame.enter_run_context run
    have fresh := Frame.Run.calls_ran_entered F.run entered hc ran
    have sel : calldataSelector n.start.context.calldata = selIsValidSignature := by
      rw [context, selector]
    have atNode := code n (inside.rawNodes (Frame.Run.calls_ran_mem_rawNodes hc ran))
      fresh (by rw [context, recipient]) sel
    rw [reply] at result
    rcases atNode with empty | ⟨frame, sized⟩
    · rw [run_emptyCode empty fresh.pc n.run] at result
      change settle c.child (.finished [] n.start.state) = _ at result
      rw [MessageExecution.settle_ok_call c.child [] _ kind] at result
      cases result
      exact absurd len (by decide)
    · have failed := managerFrame_rejects_isValidSignature frame sized sel
      have none := replyBytes_settle_of_unfinished (f := c.child) failed
      rw [result] at none
      cases none

theorem not_approved (inside : VisitIn T F) (entered : F.start.Entered)
    (scope : UsdcForkScope F.start.context.block.fork)
    (code : ∀ n ∈ Frame.Run.rawNodes T.run, n.start.Entered →
      n.start.context.recipient = manager →
      calldataSelector n.start.context.calldata = selIsValidSignature → ManagerAtQuery n) :
    ¬ Approved1271 F manager :=
  not_approved_of_noStateGas inside entered (usdcScope_noStateGas scope) code

/-- Before creation, an internal call with the manager as caller
would have to inherit that caller from the top level. -/
theorem noGrant_before {root : TopLevel.Execution} {u : Frame.Run.Visit}
    (visit : u ∈ root.run.visits) (fresh : u.frameStart = true)
    (entered : u.node.start.Entered) (scope : UsdcForkScope root.running.context.block.fork)
    (empty : ∀ v ∈ root.run.visits, v.node.start.context.recipient = manager →
      v.node.start.context.code.size = 0)
    (sender : root.running.context.caller ≠ manager) (sig : ¬ RecoveredTo u.node manager) :
    NoGrant u.node := by
  refine ⟨?_, sig, ?_⟩
  · intro caller
    rcases root_codeless_caller (usdcScope_noStateGas scope) empty visit fresh caller with
      rfl | ⟨-, eq, -⟩
    · exact sender caller
    exact sender eq
  · have inside : VisitIn (CallView.rootNode root) u.node := ⟨u, visit, fresh, rfl⟩
    apply not_approved inside entered (by rw [Frame.Run.visits_block root.run visit]; exact scope)
    intro n hn _ recp _
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
    exact .inl (empty v hv recp)

end Blanc.V4.Usdc.Books
