import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PositionManager.ViewSites
import Blanc.Uniswap.V4.Proof.IntegrityStoreFree

/-! # Position integrity for the twenty view selectors that make no external calls -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.ViewSites

/-- All six storage clauses, both protected call clauses, and the lock clause hold for every
frame entered with any of the twenty listed ABI signatures. -/
theorem view_frame_rules : PosmFrameRulesOn (· ∈ selectors) := by
  intro F member frame _stops _static _sized
  have small : entrySelector F < 2 ^ 32 :=
    of_decide_eq_true (List.all_eq_true.mp (show selectors.all (fun n => decide (n < 2 ^ 32)) = true
      by decide +kernel) _ member)
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector
    (n := entrySelector F) rfl small
  have permitted := fun (w : Frame.Run.Node) (hw : w ∈ Frame.Run.spine F.run) =>
    view_spine member frame.code frame.entered.pc frame.entered.stack word hw
  obtain ⟨shape, stores⟩ := frame_rules_without_stores (F := F)
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h)
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h)
    (fun c s hc spawn _ => by
      obtain ⟨m, op⟩ := nodeSpawn_getOp spawn
      have h := permitted c hc
      rw [op] at h
      cases h)
  exact ⟨shape, fun ref t a _ => stores ref t a⟩

end Blanc.V4.Proof
