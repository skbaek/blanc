import Blanc.Lift.UniswapV4.PositionManager.InitializeSelector
import Blanc.Composition.Uniswap.V4.Proof.IntegrityPermit2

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

/-- The initializer stores no word, writes no transient word, and calls only `initialize`. -/
private theorem initializePool_parts {F : Frame.Run.Node}
    (selector : entrySelector F = Entry.initializePool.selector) (frame : PosmFrame F) :
    (∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore))) ∧
      NoTStore F ∧ SendsNoLiquidityAction F := by
  have selected := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector selector
    (by decide +kernel : Entry.initializePool.selector < 2 ^ 32)
  have permitted (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) :=
    residual_entry_spine .initializePool frame.code frame.entered.pc frame.entered.stack selected hx
  refine ⟨(fun w hw op => by have h := permitted w hw; rw [op] at h; cases h),
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h), ?_⟩
  intro c s hc spawn _
  obtain ⟨m, op⟩ := nodeSpawn_getOp spawn
  have h := permitted c hc
  rw [op] at h
  have site : c.start.pc = 0x297a := by
    cases m <;> simp only [allowed, beq_iff_eq, Bool.false_eq_true] at h
    exact h
  rw [initialize_spawn_selector frame.code frame.entered.pc frame.noStateGas hc site spawn]
  exact ⟨by decide +kernel, by decide +kernel⟩

/-- **B2g for the pool initializer**: the frame rules for `initializePool`. -/
theorem initializePool_frame_rules : PosmFrameRulesOn (· = Entry.initializePool.selector) := by
  intro F selector frame _static _sized
  obtain ⟨noPersistent, noTransient, sends⟩ := initializePool_parts selector frame
  obtain ⟨shape, stores⟩ := frame_rules_without_stores (F := F) noPersistent noTransient sends
  exact ⟨shape, fun ref t a _ => stores ref t a⟩

/-- **The pool initializer is quiet**: no transient write, and its one call is `initialize`. -/
theorem initializePool_quiet : PosmQuietOn (· = Entry.initializePool.selector) :=
  fun _ selector frame => (initializePool_parts selector frame).2

/-- **The pool initializer stores nothing to `nextTokenId`**: it stores nothing. -/
theorem initializePool_sparesNextId : PosmSparesNextIdOn (· = Entry.initializePool.selector) :=
  fun _ selector frame _ => sparesNextId_of_noSStore (initializePool_parts selector frame).1

/-- **B2g stores nothing to `nextTokenId`**: every entry selector outside rows B2a–B2f and B2h. -/
theorem other_entry_sparesNextId : PosmSparesNextIdOn OtherEntry := by
  have views : ∀ F : Frame.Run.Node,
      entrySelector F ∈ Blanc.Lift.UniswapV4.PositionManager.ViewSites.selectors →
        PosmFrame F → PosmPreApart (ownHashes F) → SparesNextId F := by
    intro F member frame _
    have permitted := view_quiet member frame
    exact sparesNextId_of_noSStore fun w hw op => by have h := permitted w hw; rw [op] at h; cases h
  have fallback : ∀ F : Frame.Run.Node,
      entrySelector F ∉ Blanc.Lift.UniswapV4.PositionManager.FallbackDispatch.dispatchedSelectors →
        PosmFrame F → PosmPreApart (ownHashes F) → SparesNextId F := by
    intro F absent frame _
    have quiet := fallback_quiet absent frame
    exact sparesNextId_of_noSStore fun w hw op => by have h := quiet w hw; rw [op] at h; cases h
  exact otherEntry_of_parts (P := fun F => PosmFrame F → PosmPreApart (ownHashes F) → SparesNextId F)
    views external_views_sparesNextId
    (residual_of_parts (P := fun F => PosmFrame F → PosmPreApart (ownHashes F) → SparesNextId F)
      permit2_sparesNextId initializePool_sparesNextId) fallback

/-- **The pool initializer spares every record**: it stores nothing. -/
theorem initializePool_sparesRecord : PosmSparesRecordOn (· = Entry.initializePool.selector) :=
  fun _ selector frame ref t _ _ => sparesRecord_of_noSStore (initializePool_parts selector frame).1 ref t

/-- **B2g spares every record**: every entry selector outside rows B2a–B2f and B2h stores nothing. -/
theorem other_entry_sparesRecord : PosmSparesRecordOn OtherEntry := by
  have views : ∀ F : Frame.Run.Node,
      entrySelector F ∈ Blanc.Lift.UniswapV4.PositionManager.ViewSites.selectors →
        PosmFrame F → ∀ (ref : World) (t : U256) (a : Address),
          PosmPreApart (ownHashes F ++ watchedPre ref t a) → SparesRecord F ref t := by
    intro F member frame ref t _ _
    have permitted := view_quiet member frame
    exact sparesRecord_of_noSStore (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h) ref t
  have fallback : ∀ F : Frame.Run.Node,
      entrySelector F ∉ Blanc.Lift.UniswapV4.PositionManager.FallbackDispatch.dispatchedSelectors →
        PosmFrame F → ∀ (ref : World) (t : U256) (a : Address),
          PosmPreApart (ownHashes F ++ watchedPre ref t a) → SparesRecord F ref t := by
    intro F absent frame ref t _ _
    have quiet := fallback_quiet absent frame
    exact sparesRecord_of_noSStore (fun w hw op => by have h := quiet w hw; rw [op] at h; cases h) ref t
  exact otherEntry_of_parts (P := fun F => PosmFrame F → ∀ (ref : World) (t : U256) (a : Address),
      PosmPreApart (ownHashes F ++ watchedPre ref t a) → SparesRecord F ref t)
    views external_views_sparesRecord
    (residual_of_parts (P := fun F => PosmFrame F → ∀ (ref : World) (t : U256) (a : Address),
        PosmPreApart (ownHashes F ++ watchedPre ref t a) → SparesRecord F ref t)
      permit2_sparesRecord initializePool_sparesRecord) fallback

/-- **B2g**: the frame rules for every entry selector outside rows B2a–B2f and B2h. -/
theorem other_entry_frame_rules : PosmFrameRulesOn OtherEntry :=
  other_entry_rules_of_initializePool initializePool_frame_rules

/-- **B2g is quiet**: every entry selector outside rows B2a–B2f and B2h writes no transient word
and sends no liquidity action. -/
theorem other_entry_quiet : PosmQuietOn OtherEntry :=
  other_entry_quiet_of_initializePool initializePool_quiet

end Blanc.V4.Proof
