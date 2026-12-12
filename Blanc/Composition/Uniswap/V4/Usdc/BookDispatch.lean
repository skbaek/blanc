import Blanc.Composition.Uniswap.V4.Usdc.PlacePoints
import Blanc.Chain.DelegateOperand

/-! # The implementation selected at the start of a USDC frame

A direct entry runs the proxy. A delegated entry runs its current implementation
or the signature checker. This includes visits later rolled back. -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.V4.Headline
  ProxyWindows ProxyWalk PlacePoints

variable {S : UsdcPlaceSetup} {T : List Address} {root : TopLevel.Execution}

def Routed (S : UsdcPlaceSetup) (F : Frame.Run.Node) : Prop :=
  F.start.context.recipient = usdc →
    F.start.context.code = proxyCode ∨ F.start.context.code = S.codes.lib ∨
      ∃ t ∈ S.impls, wordsOf usdc F.start.state.world usdcImplSlot.toU256 = t.toU256 ∧
        F.start.context.code = S.codeOf t

theorem routed_child (P : UsdcRootInputs S T root)
    (codes : CodesAtRoot (usdc :: S.members) S.codeOf root) (entered : root.running.Entered)
    {F : Frame.Run.Node} (frm : UsdcFrmT S T root F)
    (start : UsdcInv S.impls S.admins (wordsOf usdc F.start.state.world))
    {x G : Frame.Run.Node} (hx : x ∈ Frame.Run.spine F.run) (child : childNode? x = some G) :
    Routed S G := by
  intro recp
  obtain ⟨fresh, block, held⟩ := Root.visit_facts P.toUsdcSetupFacts codes entered frm.1
  obtain ⟨f, p, pc, step, run⟩ := childNode?_spawn child
  have ctx := spine_context F.run x hx
  have scope : UsdcForkScope F.start.context.block.fork := by rw [block]; exact P.fork
  have gas : x.start.context.block.rules.stateGas = none := by
    rw [ctx, block]
    exact (codes usdc List.mem_cons_self).noStateGas
  have site : CodesHeld (usdc :: S.members) S.codeOf x.start.state.world.state :=
    fun a ha => (spine_keep_code F.run (P.memberCodes.size_ne a ha) (held a ha)).1 x hx
  rw [Frame.enter_run_context run] at recp ⊢
  by_cases op : x.start.getOp = some (.next (.message .delegatecall)) ∨
      x.start.getOp = some (.next (.message .callcode))
  · obtain ⟨recipient, route⟩ := delegate_spawn_route step gas op
    have addr := recipient.symm.trans recp
    have owner : F.start.context.recipient = usdc := by rw [← ctx]; exact addr
    have ops := Root.frame_operands P.toUsdcSetupFacts fresh scope
      (Root.runs_of_frm P.toUsdcSetupFacts frm (by rw [owner]; exact List.mem_cons_self)) start x hx
    have delegate := op.resolve_right ops.2.1
    obtain ⟨opcode, actual, sp⟩ := spawn_opcode step
    rw [delegate] at actual
    cases actual
    have target (t : Address) (mem : t ∈ S.members) {g : U256} {rest : List U256}
        (args : x.start.state.stack = g :: t.toU256 :: rest) : f.message.context.code = S.codeOf t := by
      have h := List.mem_cons_of_mem usdc mem
      exact (route t (delegatecall_spawn_codeAddress gas args (site t h)
        (P.memberCodes.not_designator t h) sp)).trans (site t h)
    obtain ⟨a, ha, code⟩ := frm.2.1 owner
    rcases List.mem_cons.mp ha with rfl | member
    · obtain ⟨-, same, -, g, rest, stack⟩ :=
        (proxy_frame (code.trans P.proxyOf) fresh x hx).2.2.2.2 delegate
      obtain ⟨t, ht, slot⟩ := start.1
      have entry : implW F.start.context F.start.state.world = t.toU256 := by
        unfold implW
        rw [owner]
        exact slot
      rw [entry] at stack
      refine .inr (.inr ⟨t, ht, ?_, target t (P.implsMembers t ht) stack⟩)
      rw [(child_start_words (P.memberCodes.size_ne usdc List.mem_cons_self) step run
        (site usdc List.mem_cons_self)).1, same]
      exact slot
    rcases P.memberKinds a member with ⟨v, hv, lib⟩ | hl
    · have msgs := (P.delegatesOnly v _ F scope rfl (code.trans hv) fresh x hx).2
      rcases msgs _ delegate with bad | bad | ⟨v22, -, g, rest, stack⟩
      · cases bad
      · cases bad
      exact .inr (.inl ((target _ (lib v22).1 stack).trans (lib v22).2))
    have msgs := (P.libPersists _ F scope rfl (code.trans hl) fresh x hx).2.1
    rcases msgs _ delegate with bad | bad <;> cases bad
  exact .inl ((spawn_code_at_recipient step gas recp (P.memberCodes.size_ne usdc List.mem_cons_self)
    (site usdc List.mem_cons_self) (P.memberCodes.not_designator usdc List.mem_cons_self)
    (fun _ h => op (.inr h)) (fun _ h => op (.inl h))).trans P.proxyOf)

theorem routed_visits (P : UsdcRootInputs S T root)
    (codes : CodesAtRoot (usdc :: S.members) S.codeOf root) (entered : root.running.Entered)
    (start : UsdcInv S.impls S.admins (wordsOf usdc root.running.state.world)) :
    ∀ F, VisitIn (rootNode root) F → Routed S F :=
  Root.visits_with P codes entered start (H := Routed S)
    (fun recp => .inl (((codes usdc List.mem_cons_self).executes recp).trans P.proxyOf))
    (fun {_} frm prior {_ _} hx edge _ => routed_child P codes entered frm prior hx edge)

end Blanc.V4.Usdc.Books
