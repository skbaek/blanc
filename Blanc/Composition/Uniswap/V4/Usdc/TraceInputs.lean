import Blanc.Lift.SpinePred
import Blanc.Composition.Uniswap.V4.Usdc.TraceForward

/-! # The originating call of a mutable USDC frame -/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.V4.Headline

variable {F : Frame.Run.Node} {i : Nat} {items : List Item}

theorem Routed.directSpawn (frm : Routed F) {x : Frame.Run.Node}
    {f : Frame} {p : Pending} {pc : Nat} {made : Call}
    (mem : x ∈ Frame.Run.spine F.run) (spawn : step x.start = .ok (.spawn f p pc))
    (msgEq : made.message = f.message)
    (who : f.message.context.recipient = usdc) (mutableCall : f.message.context.isStatic = false)
    (noDelegate : x.start.getOp ≠ some (.next (.message .delegatecall)))
    (noCode : x.start.getOp ≠ some (.next (.message .callcode))) :
    entersToken usdc made = true := by
  have ctx : x.start.context = F.start.context := spine_context F.run x mem
  have gas : x.start.context.block.rules.stateGas = none := by rw [ctx]; exact frm.legacy
  have code : (x.start.state.world.state.get usdc).code.size ≠ 0 := by
    change (x.start.state.world.state.getCode usdc).size ≠ 0
    have atSite : Codes x.start.state.world.state := frm.codes.spine mem
    rw [atSite.proxy]
    exact ProxyCarry.code_size_ne
  have kind := (create_recipient_ne spawn code).resolve_right (fun h => h who)
  obtain ⟨op, hop, msg⟩ := spawn_opcode spawn
  cases op with
  | delegatecall => exact (noDelegate hop).elim
  | callcode => exact (noCode hop).elim
  | create =>
    have h := message_create_kind x.start.context x.start.state
    rw [msg] at h
    exact absurd kind (by rw [show f.message.kind = .create from h]; decide)
  | create2 =>
    have h := message_create2_kind x.start.context x.start.state
    rw [msg] at h
    exact absurd kind (by rw [show f.message.kind = .create from h]; decide)
  | staticcall =>
    obtain ⟨_, _, _, _, _, _, _, stack⟩ := staticcall_spawn_stack gas msg
    exact Bool.noConfusion (mutableCall.symm.trans (staticcall_spawn_static stack gas msg))
  | call =>
    obtain ⟨_, _, _, _, _, _, _, _, stack⟩ := call_spawn_stack gas msg
    obtain ⟨_, target, recipient, _⟩ := call_spawn_message stack gas msg
    rw [entersToken, msgEq]
    simp only [kind, call_spawn_transfersValue gas msg, Bool.or_true, and_true, decide_eq_true_eq]
    exact ⟨target.trans (congrArg some (recipient.symm.trans who)), who⟩

theorem Routed.direct (frm : Routed F) (c : RanAt F i)
    (who : c.cr.context.recipient = usdc) (mutableCall : c.cr.context.isStatic = false)
    (noDelegate : c.r.getOp ≠ some (.next (.message .delegatecall)))
    (noCode : c.r.getOp ≠ some (.next (.message .callcode))) :
    entersToken usdc c.made = true := by
  rw [Frame.enter_run_context c.entered] at who mutableCall
  exact frm.directSpawn c.node_mem c.stepped rfl who mutableCall noDelegate noCode

/-- The caller and bytes of any mutable USDC handler come from the call that
entered the proxy. The predicate records how to locate that call. -/
def Origin (P : Call → Prop) (F : Frame.Run.Node) : Prop :=
  F.start.context.recipient = usdc → F.start.context.isStatic = false →
    F.start.context.code ≠ mainnetCodes.lib →
    ∃ made, Input F made ∧ entersToken usdc made = true ∧ P made

theorem Origin.child {P Q : Call → Prop} (h : Origin P F) (frm : Routed F)
    (wired : UsdcWired F.start.state.world) (c : RanAt F i)
    (direct : entersToken usdc c.made = true → Q c.made)
    (keep : entersToken usdc c.made = false → ∀ made, P made → Q made) :
    Origin Q c.childNode := by
  intro who mutableCall notLib
  rcases frm.childKind wired c who with ⟨_, nd, nc⟩ | ⟨_, parent, proxy, op⟩ | lib
  · have enters := frm.direct c who mutableCall nd nc
    refine ⟨c.made, ?_, enters, direct enters⟩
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
    obtain ⟨made, input, enters, seen⟩ := h parent mutableParent
      (fun eq => proxySize (congrArg ByteArray.size (proxy.symm.trans eq)))
    refine ⟨made, input.forward frm proxy c op, enters, keep ?_ made seen⟩
    obtain ⟨kind, atOp, spawn⟩ := spawn_opcode c.stepped
    rw [op] at atOp
    cases atOp
    have ctx : c.r.context = F.start.context := spine_context F.run c.node c.node_mem
    have legacy : c.r.context.block.rules.stateGas = none := by rw [ctx]; exact frm.legacy
    obtain ⟨call, flag, _⟩ := delegatecall_spawn_fields legacy spawn
    simp only [entersToken, RanAt.made, call, flag, Option.isNone_some, Bool.or_self,
      Bool.false_eq_true, and_false, decide_false]
  exact (notLib lib).elim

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
  have parent : Origin (fun made => ∃ inside after, Item.call made inside after ∈ everywhere items) F := by
    intro who mutableCall notLib
    obtain ⟨made, inside, after, input, enters, seen⟩ := h.origin who mutableCall notLib
    exact ⟨made, input, enters, inside, after, seen⟩
  have child := parent.child (Q := fun made => ∃ inside after,
    Item.call made inside after ∈ everywhere items) frm wired c
    (fun _ => ⟨_, _, h.listed _ c.item_mem⟩) (fun _ _ seen => seen)
  intro who mutableCall notLib
  obtain ⟨made, input, enters, inside, after, seen⟩ := child who mutableCall notLib
  exact ⟨made, inside, after, input, enters, seen⟩

end Blanc.V4.Usdc.Trace
