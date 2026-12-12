import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PositionManager.ViewSites
import Blanc.Composition.Uniswap.V4.Proof.IntegrityStoreFree

/-! # Position integrity for the twenty view selectors that make no external calls -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.ViewSites

/-- **A frame entered with one of the twenty call-free views** runs only quiet instructions: no
store and no message operation. -/
theorem view_quiet {F : Frame.Run.Node} (member : entrySelector F ∈ selectors) (frame : PosmFrame F) :
    ∀ w ∈ Frame.Run.spine F.run, quiet (w.start.context.code.getOp w.start.pc) = true := by
  have small : entrySelector F < 2 ^ 32 :=
    of_decide_eq_true (List.all_eq_true.mp (show selectors.all (fun n => decide (n < 2 ^ 32)) = true
      by decide +kernel) _ member)
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector
    (n := entrySelector F) rfl small
  exact fun w hw => view_spine member frame.code frame.entered.pc frame.entered.stack word hw

/-- **The twenty call-free views are quiet**: no transient write, no call at all. -/
theorem view_entries_quiet : PosmQuietOn (· ∈ selectors) := by
  intro F member frame
  have permitted := view_quiet member frame
  refine ⟨(fun w hw op => by have h := permitted w hw; rw [op] at h; cases h), ?_⟩
  intro c s hc spawn _
  obtain ⟨m, op⟩ := nodeSpawn_getOp spawn
  have h := permitted c hc
  rw [op] at h
  cases h

/-- All six storage clauses, both protected call clauses, and the lock clause hold for every
frame entered with any of the twenty listed ABI signatures. -/
theorem view_frame_rules : PosmFrameRulesOn (· ∈ selectors) := by
  intro F member frame _static _sized
  have permitted := view_quiet member frame
  obtain ⟨noTransient, sends⟩ := view_entries_quiet F member frame
  obtain ⟨shape, stores⟩ := frame_rules_without_stores (F := F)
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h) noTransient sends
  exact ⟨shape, fun ref t a _ => stores ref t a⟩

end Blanc.V4.Proof
