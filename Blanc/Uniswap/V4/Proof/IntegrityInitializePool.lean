import Blanc.Lift.UniswapV4.PositionManager.InitializeSelector
import Blanc.Uniswap.V4.Proof.IntegrityPermit2

/-! # Integrity of the position manager's pool initializer, and the whole B2g row

`initializePool(PoolKey,uint160)` makes no own-frame storage write and one call, at `0x297a`,
whose calldata carries `initialize`'s selector. So it neither stores a watched word nor calls the
pool manager's `modifyLiquidity` or `unlock`. With the other residual entries
(`other_entry_rules_of_initializePool`) this closes B2g.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4
open Blanc.Lift hiding Entry
open Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites
open Blanc.Lift.UniswapV4.PositionManager.InitializePool

/-- **B2g for the pool initializer**: the frame rules for `initializePool`. -/
theorem initializePool_frame_rules : PosmFrameRulesOn (· = Entry.initializePool.selector) := by
  intro F selector frame _stops _static _sized
  have selected := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector selector
    (by decide +kernel : Entry.initializePool.selector < 2 ^ 32)
  have permitted (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) :=
    residual_entry_spine .initializePool frame.code frame.entered.pc frame.entered.stack selected hx
  obtain ⟨shape, stores⟩ := frame_rules_without_stores (F := F)
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h)
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h)
    (fun c s hc spawn _ => by
      obtain ⟨m, op⟩ := nodeSpawn_getOp spawn
      have h := permitted c hc
      rw [op] at h
      have site : c.start.pc = 0x297a := by
        cases m <;> simp only [allowed, beq_iff_eq, Bool.false_eq_true] at h
        exact h
      rw [initialize_spawn_selector frame.code frame.entered.pc frame.noStateGas hc site spawn]
      exact ⟨by decide +kernel, by decide +kernel⟩)
  exact ⟨shape, fun ref t a _ => stores ref t a⟩

/-- **B2g**: the frame rules for every entry selector outside rows B2a–B2f and B2h. -/
theorem other_entry_frame_rules : PosmFrameRulesOn OtherEntry :=
  other_entry_rules_of_initializePool initializePool_frame_rules

end Blanc.V4.Proof
