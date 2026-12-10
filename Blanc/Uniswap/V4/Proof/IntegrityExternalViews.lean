import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PositionManager.PositionLiquiditySite
import Blanc.Lift.UniswapV4.PositionManager.TokenURISite
import Blanc.Uniswap.V4.Proof.IntegrityStoreFree

/-! # Integrity of the position-manager views with external calls -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.ExternalViewSites

private theorem external_view_rules (view : View)
    (safe : ∀ {F c : Frame.Run.Node} {s : Spawn}, PosmFrame F →
      c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
      c.start.pc = view.site →
      c.start.context.code.getOp c.start.pc = some (.next (.message .staticcall)) →
      s.child.message.context.recipient = manager →
        calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
        calldataSelector s.child.message.context.calldata ≠ selUnlockSent) :
    PosmFrameRulesOn (· = view.selector) := by
  intro F selector frame _stops _static _sized
  have bound : view.selector < 2 ^ 32 := by cases view <;> decide +kernel
  have selected := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector selector bound
  have permitted := fun (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) =>
    external_view_spine view frame.code frame.entered.pc frame.entered.stack selected hx
  obtain ⟨shape, stores⟩ := frame_rules_without_stores (F := F)
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h)
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h)
    (fun c s hc spawn => by
      obtain ⟨site, opcode⟩ :=
        external_view_spawn view frame.code frame.entered.pc frame.entered.stack selected hc spawn
      exact safe frame hc spawn site opcode)
  exact ⟨shape, fun ref t a _ => stores ref t a⟩

/-- The view performs no own-frame storage writes. Its only call is static and goes to the
deployed descriptor, whose address differs from the pool manager. -/
theorem tokenURI_frame_rules : PosmFrameRulesOn (· = View.tokenURI.selector) := by
  apply external_view_rules .tokenURI
  intro F c s frame member spawn site opcode toManager
  have recipient := (tokenURI_spawn_recipient frame.code frame.entered.pc frame.noStateGas
    member site opcode spawn).1
  exact ((by decide : tokenDescriptor ≠ manager) (recipient.symm.trans toManager)).elim

/-- The liquidity getter performs no own-frame storage writes. Its only call to the pool
manager uses the `extsload(bytes32)` selector. -/
theorem positionLiquidity_frame_rules : PosmFrameRulesOn (· = View.positionLiquidity.selector) := by
  apply external_view_rules .positionLiquidity
  intro F c s frame member spawn site opcode _
  have query := (positionLiquidity_spawn_query frame.code frame.entered.pc frame.noStateGas
    member site opcode spawn).2.2
  rw [query]
  decide +kernel

/-- The B2g frame rules for both views that make external calls. -/
theorem external_views_frame_rules :
    PosmFrameRulesOn (· ∈ [View.tokenURI.selector, View.positionLiquidity.selector]) := by
  intro F member
  rcases List.mem_cons.mp member with tokenURI | liquidity
  · exact tokenURI_frame_rules F tokenURI
  · exact positionLiquidity_frame_rules F (List.mem_singleton.mp liquidity)

end Blanc.V4.Proof
