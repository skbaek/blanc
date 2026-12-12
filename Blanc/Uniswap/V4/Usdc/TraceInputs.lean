import Blanc.Lift.SpinePred
import Blanc.Uniswap.V4.Usdc.TraceForward

/-! # The originating call of a mutable USDC frame -/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline

variable {F : Frame.Run.Node} {i : Nat} {items : List Item}

theorem Routed.direct (frm : Routed F) (c : RanAt F i)
    (who : c.cr.context.recipient = usdc) (mutableCall : c.cr.context.isStatic = false)
    (noDelegate : c.r.getOp ≠ some (.next (.message .delegatecall)))
    (noCode : c.r.getOp ≠ some (.next (.message .callcode))) :
    entersToken usdc c.made = true := by
  have ctx : c.r.context = F.start.context := spine_context F.run c.node c.node_mem
  have gas : c.r.context.block.rules.stateGas = none := by rw [ctx]; exact frm.legacy
  have code : (c.r.state.world.state.get usdc).code.size ≠ 0 := by
    change (c.r.state.world.state.getCode usdc).size ≠ 0
    have atSite : Codes c.r.state.world := frm.codes.spine c.node_mem
    rw [atSite.proxy]
    exact ProxyCarry.code_size_ne
  rw [Frame.enter_run_context c.entered] at who mutableCall
  have kind := (create_recipient_ne c.stepped code).resolve_right (fun h => h who)
  obtain ⟨op, hop, msg⟩ := spawn_opcode c.stepped
  cases op with
  | delegatecall => exact (noDelegate hop).elim
  | callcode => exact (noCode hop).elim
  | create =>
    have h := message_create_kind c.r.context c.r.state
    rw [msg] at h
    exact absurd kind (by rw [show c.f.message.kind = .create from h]; decide)
  | create2 =>
    have h := message_create2_kind c.r.context c.r.state
    rw [msg] at h
    exact absurd kind (by rw [show c.f.message.kind = .create from h]; decide)
  | staticcall =>
    obtain ⟨_, _, _, _, _, _, _, stack⟩ := staticcall_spawn_stack gas msg
    exact Bool.noConfusion (mutableCall.symm.trans (staticcall_spawn_static stack gas msg))
  | call =>
    obtain ⟨_, _, _, _, _, _, _, _, stack⟩ := call_spawn_stack gas msg
    obtain ⟨_, target, recipient, _⟩ := call_spawn_message stack gas msg
    rw [entersToken, RanAt.made]
    simp only [kind, call_spawn_transfersValue gas msg, Bool.or_true, and_true, decide_eq_true_eq]
    exact ⟨target.trans (congrArg some (recipient.symm.trans who)), who⟩

/-- The enclosing call is still available when the implementation runs.
Library calls and static calls cannot write any of the watched words. -/
structure Listed (items : List Item) (F : Frame.Run.Node) : Prop where
  listed : ∀ x ∈ everywhere (did F.run), x ∈ everywhere items
  origin : F.start.context.recipient = usdc → F.start.context.isStatic = false →
    F.start.context.code ≠ mainnetCodes.lib →
    ∃ made inside after, Input F made ∧ entersToken usdc made = true ∧
      Item.call made inside after ∈ everywhere items

theorem Listed.child (h : Listed items F) (frm : Routed F)
    (wired : UsdcWired F.start.state.world) (c : RanAt F i)
    (success : succeeded c.made.result = true) : Listed items c.childNode := by
  refine ⟨fun x seen => h.listed x (c.child_mem success x seen), ?_⟩
  intro who mutableCall notLib
  rcases frm.childKind wired c who with ⟨_, nd, nc⟩ | ⟨_, parent, proxy, op⟩ | lib
  · refine ⟨c.made, _, _, ?_, frm.direct c who mutableCall nd nc, h.listed _ c.item_mem⟩
    have entered := Frame.enter_run_context c.entered
    exact ⟨congrArg CallContext.caller entered, congrArg CallContext.calldata entered, rfl⟩
  · have mutableParent : F.start.context.isStatic = false := by
      apply Bool.eq_false_iff.mpr
      intro static
      rw [← spine_context F.run c.node c.node_mem] at static
      have child := (step_spawn_static c.stepped static).2
      rw [← Frame.enter_run_context c.entered] at child
      exact Bool.noConfusion (mutableCall.symm.trans child)
    have proxySize : PlacePoints.proxyCode.size ≠ mainnetCodes.lib.size := by decide +kernel
    obtain ⟨made, inside, after, input, enters, seen⟩ := h.origin parent mutableParent
      (fun eq => proxySize (congrArg ByteArray.size (proxy.symm.trans eq)))
    exact ⟨made, inside, after, input.forward frm proxy c op, enters, seen⟩
  exact (notLib lib).elim

end Blanc.V4.Usdc.Trace
