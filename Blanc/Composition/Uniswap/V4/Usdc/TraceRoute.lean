import Blanc.Composition.Uniswap.V4.Usdc.HistoricalMembers
import Blanc.Composition.Uniswap.V4.Usdc.LinkedLibrary
import Blanc.Composition.Uniswap.V4.Usdc.PlacePoints
import Blanc.Composition.Uniswap.V4.Usdc.ProxyCarry
import Blanc.Composition.Uniswap.V4.Usdc.TraceWiring

/-! # Code reached in USDC storage after the last implementation change

Ordinary calls enter the proxy. Its delegate runs the implementation read
at entry. The implementation's only delegate is the signature checker,
and the checker has no delegate or storage write.
-/

namespace Blanc.V4.Usdc.Trace

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Chain.PlaceCarry Blanc.Lift
open Blanc.V4.Headline ProxyWindows ProxyWalk

variable {F x : Frame.Run.Node} {i : Nat}

/-- The three runtime bytecodes used by USDC at a block boundary or during a call. -/
structure Codes (s : State) : Prop where
  proxy : s.getCode usdc = PlacePoints.proxyCode
  impl : s.getCode usdcImpl = mainnetCodes.v22
  checker : s.getCode usdcSignatureChecker = mainnetCodes.lib

private theorem implMember : usdcImpl ∈ usdcRunsAs := by decide +kernel
private theorem checkerMember : usdcSignatureChecker ∈ usdcRunsAs := by decide +kernel

theorem Codes.spine (h : Codes F.start.state.world.state) (mem : x ∈ Frame.Run.spine F.run) :
    Codes x.start.state.world.state :=
  ⟨(spine_keep_code F.run ProxyCarry.code_size_ne h.proxy).1 x mem,
    (spine_keep_code F.run (mainnetMemberCodes.size_ne _ implMember) h.impl).1 x mem,
    (spine_keep_code F.run (mainnetMemberCodes.size_ne _ checkerMember) h.checker).1 x mem⟩

/-- The three code accounts survive entry to any spawned frame. -/
theorem Codes.spawn {r cr : Frame.Running} {f : Frame} {p : Pending} {pc : Nat}
    (h : Codes r.state.world.state) (stepped : step r = .ok (.spawn f p pc))
    (entered : enter f = .run cr) : Codes cr.state.world.state :=
  ⟨(child_start_words ProxyCarry.code_size_ne stepped entered h.proxy).2,
    (child_start_words (mainnetMemberCodes.size_ne _ implMember) stepped entered h.impl).2,
    (child_start_words (mainnetMemberCodes.size_ne _ checkerMember) stepped entered h.checker).2⟩

theorem Codes.child (c : RanAt F i) (h : Codes F.start.state.world.state) :
    Codes c.cr.state.world.state :=
  (h.spine c.node_mem).spawn c.stepped c.entered

def Executes (F : Frame.Run.Node) : Prop :=
  F.start.context.code = PlacePoints.proxyCode ∨ F.start.context.code = mainnetCodes.v22 ∨
    F.start.context.code = mainnetCodes.lib

structure Routed (F : Frame.Run.Node) : Prop where
  fresh : F.start.Entered
  legacy : F.start.context.block.rules.stateGas = none
  codes : Codes F.start.state.world.state
  route : F.start.context.recipient = usdc → Executes F

theorem implementationWord (who : F.start.context.recipient = usdc)
    (wired : UsdcWired F.start.state.world) :
    implW F.start.context F.start.state.world = usdcImpl.toU256 := by
  rw [ProxyCarry.implW_usdc who]
  exact U256.toNat_inj _ _ wired.1

theorem adminWord (who : F.start.context.recipient = usdc)
    (wired : UsdcWired F.start.state.world) :
    admW F.start.context F.start.state.world &&& mask160 = usdcAdmin.toU256 := by
  rw [ProxyCarry.admW_usdc who, show ProxyCarry.admAt F.start.state.world = usdcAdmin.toU256 from
    U256.toNat_inj _ _ wired.2, PlacePoints.mask_addr]

theorem Routed.noDestruct (frm : Routed F) (who : F.start.context.recipient = usdc)
    (mem : x ∈ Frame.Run.spine F.run) : x.start.getOp ≠ some (.halt .selfdestruct) := by
  rcases frm.route who with proxy | impl | lib
  · exact (proxy_frame proxy frm.fresh x mem).1
  · exact (v22Ops impl frm.fresh mem).1
  · exact (libraryOps lib frm.fresh mem).1

/-- The route also specifies which call's arguments the child sees. -/
def ChildRoute (c : RanAt F i) : Prop :=
  (c.cr.context.code = PlacePoints.proxyCode ∧
    c.r.getOp ≠ some (.next (.message .delegatecall)) ∧
    c.r.getOp ≠ some (.next (.message .callcode))) ∨
  (c.cr.context.code = mainnetCodes.v22 ∧ F.start.context.recipient = usdc ∧
    F.start.context.code = PlacePoints.proxyCode ∧
    c.r.getOp = some (.next (.message .delegatecall))) ∨
  c.cr.context.code = mainnetCodes.lib

theorem Routed.childKind (frm : Routed F) (wired : UsdcWired F.start.state.world)
    (c : RanAt F i) (who : c.cr.context.recipient = usdc) : ChildRoute c := by
  have ctx : c.r.context = F.start.context := spine_context F.run c.node c.node_mem
  have stateGas : c.r.context.block.rules.stateGas = none := by
    rw [ctx]
    exact frm.legacy
  have codes : Codes c.r.state.world.state := frm.codes.spine c.node_mem
  have childCtx : c.cr.context = c.f.message.context := Frame.enter_run_context c.entered
  rw [childCtx] at who
  unfold ChildRoute
  rw [childCtx]
  by_cases special : c.r.getOp = some (.next (.message .delegatecall)) ∨
      c.r.getOp = some (.next (.message .callcode))
  · obtain ⟨recip, route⟩ := delegate_spawn_route c.stepped stateGas special
    have parent : F.start.context.recipient = usdc := by rw [← ctx, ← recip, who]
    obtain ⟨op, hop, msg⟩ := spawn_opcode c.stepped
    rcases frm.route parent with proxy | impl | lib
    · have kinds := (proxy_frame proxy frm.fresh c.node c.node_mem).2.1
      rcases kinds op hop with rfl | rfl
      · rcases special with h | h <;> rw [hop] at h <;> cases h
      have guard := proxy_operandSafe (A := [usdcImpl]) proxy frm.fresh
        ⟨usdcImpl, List.mem_cons_self, implementationWord parent wired⟩ c.node c.node_mem
      obtain ⟨dest, member, gas, tail, stack⟩ := guard.2.2 hop
      cases List.mem_singleton.mp member
      have target := delegatecall_spawn_codeAddress stateGas stack codes.impl
        (mainnetMemberCodes.not_designator _ implMember) msg
      exact .inr (.inl ⟨(route _ target).trans codes.impl, parent, proxy, hop⟩)
    · have kinds := (v22Ops impl frm.fresh c.node_mem).2
      rcases kinds op hop with rfl | rfl | ⟨rfl, _, _, stack⟩
      · rcases special with h | h <;> rw [hop] at h <;> cases h
      · rcases special with h | h <;> rw [hop] at h <;> cases h
      have target := delegatecall_spawn_codeAddress stateGas stack codes.checker
        (mainnetMemberCodes.not_designator _ checkerMember) msg
      exact .inr (.inr ((route _ target).trans codes.checker))
    · have kinds := (libraryOps lib frm.fresh c.node_mem).2.1
      rcases kinds op hop with rfl | rfl <;>
        rcases special with h | h <;> rw [hop] at h <;> cases h
  · exact .inl ⟨spawn_code_at_recipient c.stepped stateGas who ProxyCarry.code_size_ne codes.proxy
      ProxyCarry.code_not_designator (fun _ h => special (.inr h)) (fun _ h => special (.inl h)),
      fun h => special (.inl h), fun h => special (.inr h)⟩

theorem Routed.childRoute (frm : Routed F) (wired : UsdcWired F.start.state.world)
    (c : RanAt F i) (who : c.cr.context.recipient = usdc) : Executes c.childNode := by
  exact (frm.childKind wired c who).imp And.left (fun h => h.imp_left And.left)

end Blanc.V4.Usdc.Trace
