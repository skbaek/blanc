import Blanc.Chain.FrameInProgress
import Blanc.Composition.Uniswap.V4.Usdc.TraceRoot

/-! # USDC routing along a frame in progress

The frame containing a site can still be running. Its visit and code route
carry through a parent step or into a child entered from outside USDC.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline

variable {T F x G : Frame.Run.Node}

private theorem childNode_of_entered (enters : enteredNode? x = some G) :
    childNode? x = some G := by
  rcases x with ⟨r, out, run⟩
  cases run <;> exact enters

private theorem Routed.spineLegacy (frm : Routed F) (mem : x ∈ Frame.Run.spine F.run) :
    x.start.context.block.rules.stateGas = none := by
  rw [spine_context F.run x mem]
  exact frm.legacy

/-- A spawn into USDC from another recipient cannot inherit the caller's storage context. -/
theorem Routed.outsideSpawnOps (frm : Routed F) (mem : x ∈ Frame.Run.spine F.run)
    (other : x.start.context.recipient ≠ usdc) {f : Frame} {p : Pending} {pc : Nat}
    (stepped : step x.start = .ok (.spawn f p pc)) (who : f.message.context.recipient = usdc) :
    x.start.getOp ≠ some (.next (.message .delegatecall)) ∧
      x.start.getOp ≠ some (.next (.message .callcode)) := by
  have notDelegating : ¬ (x.start.getOp = some (.next (.message .delegatecall)) ∨
      x.start.getOp = some (.next (.message .callcode))) := by
    intro op
    exact other ((delegate_spawn_route stepped (frm.spineLegacy mem) op).1.symm.trans who)
  exact ⟨fun op => notDelegating (.inl op), fun op => notDelegating (.inr op)⟩

/-- An entered child of an outside site inherits the code facts. If it enters USDC, it runs
the proxy. This includes a child whose caller fails to take its reply. -/
theorem Routed.outsideChild (frm : Routed F) (mem : x ∈ Frame.Run.spine F.run)
    (other : x.start.context.recipient ≠ usdc) (enters : enteredNode? x = some G) : Routed G := by
  obtain ⟨f, p, pc, stepped, entered⟩ := childNode?_spawn (childNode_of_entered enters)
  have legacy := frm.spineLegacy mem
  have atSite := frm.codes.spine mem
  have ctx := Frame.enter_run_context entered
  refine ⟨step_spawn_enter_entered stepped entered (ProxyCarry.spine_gas frm.fresh mem),
    ?_, atSite.spawn stepped entered, ?_⟩
  · rw [ctx, step_spawn_rules stepped]
    exact legacy
  · intro who
    rw [ctx] at who
    obtain ⟨noDelegate, noCallcode⟩ := frm.outsideSpawnOps mem other stepped who
    have code := spawn_code_at_recipient stepped legacy who ProxyCarry.code_size_ne atSite.proxy
      ProxyCarry.code_not_designator (fun _ => noCallcode) (fun _ => noDelegate)
    exact .inl ((congrArg CallContext.code ctx).trans code)

/-- A site on the spine of a routed frame that the enclosing run visits. -/
def OpenSite (T site : Frame.Run.Node) : Prop :=
  ∃ F, VisitIn T F ∧ Routed F ∧ site ∈ Frame.Run.spine F.run

theorem OpenSite.next {site resumed : Frame.Run.Node} (h : OpenSite T site)
    (_other : site.start.context.recipient ≠ usdc) (resumes : site.parentNext = some resumed) :
    OpenSite T resumed := by
  obtain ⟨F, visit, route, mem⟩ := h
  refine ⟨F, visit, route, CallView.spine_mem_trans mem ?_⟩
  rw [spine_of_parentNext_some resumes]
  exact List.mem_cons_of_mem _ (spine_self_mem resumed)

theorem OpenSite.enter {site callee : Frame.Run.Node} (h : OpenSite T site)
    (other : site.start.context.recipient ≠ usdc) (enters : enteredNode? site = some callee) :
    OpenSite T callee := by
  obtain ⟨F, visit, route, mem⟩ := h
  exact ⟨callee, visitIn_child visit mem (childNode_of_entered enters),
    route.outsideChild mem other enters, spine_self_mem callee⟩

theorem OpenSite.root {hist : History} {run : List Item} {root : TopLevel.Execution}
    (h : Current hist run root) : OpenSite (rootNode root) (rootNode root) :=
  ⟨rootNode root, visitIn_self _, h.routed, spine_self_mem _⟩

end Blanc.V4.Usdc.Trace
