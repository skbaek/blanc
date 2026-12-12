import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Composition.Lift.UniswapV4.PositionManager.PositionLiquiditySite
import Blanc.Lift.UniswapV4.PositionManager.TokenURISite
import Blanc.Composition.Uniswap.V4.Proof.IntegrityStoreFree

/-! # Integrity of the position-manager views with external calls -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

/-- What a view's one call site sends the manager, if it reaches it. -/
private def SiteSafe (view : View) : Prop :=
  ∀ {F c : Frame.Run.Node} {s : Spawn}, PosmFrame F →
    c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
    c.start.pc = view.site →
    c.start.context.code.getOp c.start.pc = some (.next (.message .staticcall)) →
    s.child.message.context.recipient = manager →
      calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
      calldataSelector s.child.message.context.calldata ≠ selUnlockSent

/-- A view frame stores no word, writes no transient word, and sends no liquidity action. -/
private theorem external_view_parts (view : View) (safe : SiteSafe view) {F : Frame.Run.Node}
    (selector : entrySelector F = view.selector) (frame : PosmFrame F) :
    (∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore))) ∧
      NoTStore F ∧ SendsNoLiquidityAction F := by
  have bound : view.selector < 2 ^ 32 := by cases view <;> decide +kernel
  have selected := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector selector bound
  have permitted := fun (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) =>
    external_view_spine view frame.code frame.entered.pc frame.entered.stack selected hx
  refine ⟨(fun w hw op => by have h := permitted w hw; rw [op] at h; cases h),
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h), ?_⟩
  intro c s hc spawn
  obtain ⟨site, opcode⟩ :=
    external_view_spawn view frame.code frame.entered.pc frame.entered.stack selected hc spawn
  exact safe frame hc spawn site opcode

private theorem external_view_rules (view : View) (safe : SiteSafe view) :
    PosmFrameRulesOn (· = view.selector) := by
  intro F selector frame _static _sized
  obtain ⟨noPersistent, noTransient, sends⟩ := external_view_parts view safe selector frame
  obtain ⟨shape, stores⟩ := frame_rules_without_stores (F := F) noPersistent noTransient sends
  exact ⟨shape, fun ref t a _ => stores ref t a⟩

/-- The descriptor call of `tokenURI` does not reach the manager. -/
private theorem tokenURI_safe : SiteSafe .tokenURI := by
  intro F c s frame member spawn site opcode toManager
  have recipient := (tokenURI_spawn_recipient frame.code frame.entered.pc frame.noStateGas
    member site opcode spawn).1
  exact ((by decide : tokenDescriptor ≠ manager) (recipient.symm.trans toManager)).elim

/-- The manager call of `positionLiquidity` is `extsload(bytes32)`. -/
private theorem positionLiquidity_safe : SiteSafe .positionLiquidity := by
  intro F c s frame member spawn site opcode _
  have query := (positionLiquidity_spawn_query frame.code frame.entered.pc frame.noStateGas
    member site opcode spawn).2.2
  rw [query]
  decide +kernel

/-- The view performs no own-frame storage writes. Its only call is static and goes to the
deployed descriptor, whose address differs from the pool manager. -/
theorem tokenURI_frame_rules : PosmFrameRulesOn (· = View.tokenURI.selector) :=
  external_view_rules .tokenURI tokenURI_safe

/-- The liquidity getter performs no own-frame storage writes. Its only call to the pool
manager uses the `extsload(bytes32)` selector. -/
theorem positionLiquidity_frame_rules : PosmFrameRulesOn (· = View.positionLiquidity.selector) :=
  external_view_rules .positionLiquidity positionLiquidity_safe

/-- The B2g frame rules for both views that make external calls. -/
theorem external_views_frame_rules :
    PosmFrameRulesOn (· ∈ [View.tokenURI.selector, View.positionLiquidity.selector]) := by
  intro F member
  rcases List.mem_cons.mp member with tokenURI | liquidity
  · exact tokenURI_frame_rules F tokenURI
  · exact positionLiquidity_frame_rules F (List.mem_singleton.mp liquidity)

/-- **Both views that make external calls store nothing to `nextTokenId`**: they store nothing. -/
theorem external_views_sparesNextId :
    PosmSparesNextIdOn (· ∈ [View.tokenURI.selector, View.positionLiquidity.selector]) := by
  intro F member frame _
  rcases List.mem_cons.mp member with tokenURI | liquidity
  · exact sparesNextId_of_noSStore (external_view_parts .tokenURI tokenURI_safe tokenURI frame).1
  · exact sparesNextId_of_noSStore (external_view_parts .positionLiquidity positionLiquidity_safe
      (List.mem_singleton.mp liquidity) frame).1

/-- **Both views that make external calls spare every record**: they store nothing. -/
theorem external_views_sparesRecord :
    PosmSparesRecordOn (· ∈ [View.tokenURI.selector, View.positionLiquidity.selector]) := by
  intro F member frame ref t _ _
  rcases List.mem_cons.mp member with tokenURI | liquidity
  · exact sparesRecord_of_noSStore (external_view_parts .tokenURI tokenURI_safe tokenURI frame).1 ref t
  · exact sparesRecord_of_noSStore (external_view_parts .positionLiquidity positionLiquidity_safe
      (List.mem_singleton.mp liquidity) frame).1 ref t

/-- **Both views that make external calls are quiet**: no transient write, and their one call
is not a liquidity action. -/
theorem external_views_quiet :
    PosmQuietOn (· ∈ [View.tokenURI.selector, View.positionLiquidity.selector]) := by
  intro F member frame
  rcases List.mem_cons.mp member with tokenURI | liquidity
  · exact (external_view_parts .tokenURI tokenURI_safe tokenURI frame).2
  · exact (external_view_parts .positionLiquidity positionLiquidity_safe
      (List.mem_singleton.mp liquidity) frame).2

end Blanc.V4.Proof
