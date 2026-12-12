import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PositionManager.Permit2Target
import Blanc.Composition.Uniswap.V4.Proof.IntegrityOtherEntry

/-! # Integrity of the position manager's Permit2 forwarders

`permit(address,PermitSingle,bytes)` and `permitBatch(address,PermitBatch,bytes)` make no
own-frame storage write and one call, at the shared `0x4cf`, whose target is the embedded
Permit2 address. So neither entry stores a watched word or calls the pool manager.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4
open Blanc.Lift hiding Entry
open Blanc.Lift.UniswapV4.PositionManager.ResidualEntrySites
open Blanc.Lift.UniswapV4.PositionManager.Permit2

private theorem forwarder_parts (entry : Entry) (forwarder : entry.site = 0x4cf)
    (bound : entry.selector < 2 ^ 32) {F : Frame.Run.Node} (selector : entrySelector F = entry.selector)
    (frame : PosmFrame F) :
    (∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore))) ∧
      NoTStore F ∧ SendsNoLiquidityAction F := by
  have selected := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector selector bound
  have permitted (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) :=
    residual_entry_spine entry frame.code frame.entered.pc frame.entered.stack selected hx
  refine ⟨(fun w hw op => by have h := permitted w hw; rw [op] at h; cases h),
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h), ?_⟩
  refine sendsNoLiquidityAction_of_offManager fun c s hc spawn toManager => ?_
  obtain ⟨m, op⟩ := nodeSpawn_getOp spawn
  have h := permitted c hc
  rw [op] at h
  have site : c.start.pc = 0x4cf := by
    cases m <;> simp only [allowed, beq_iff_eq, Bool.false_eq_true] at h
    exact h.trans forwarder
  have recipient := permit2_spawn_recipient frame.code frame.entered.pc frame.noStateGas hc site
    spawn
  exact (by decide : permit2Address ≠ manager) (recipient.symm.trans toManager)

private theorem forwarder_rules (entry : Entry) (forwarder : entry.site = 0x4cf)
    (bound : entry.selector < 2 ^ 32) : PosmFrameRulesOn (· = entry.selector) := by
  intro F selector frame _static _sized
  obtain ⟨noPersistent, noTransient, sends⟩ := forwarder_parts entry forwarder bound selector frame
  obtain ⟨shape, stores⟩ := frame_rules_without_stores (F := F) noPersistent noTransient sends
  exact ⟨shape, fun ref t a _ => stores ref t a⟩

/-- **B2g for the Permit2 forwarders**: the frame rules for `permit` and `permitBatch`. -/
theorem permit2_frame_rules :
    PosmFrameRulesOn (· ∈ [Entry.permit.selector,
      Entry.permitBatch.selector]) := by
  intro F member
  rcases List.mem_cons.mp member with single | batch
  · exact forwarder_rules .permit rfl (by decide +kernel) F single
  · exact forwarder_rules .permitBatch rfl (by decide +kernel) F (List.mem_singleton.mp batch)

/-- **The Permit2 forwarders are quiet**: no transient write, and their one call goes to Permit2. -/
theorem permit2_quiet :
    PosmQuietOn (· ∈ [Entry.permit.selector, Entry.permitBatch.selector]) := by
  intro F member frame
  rcases List.mem_cons.mp member with single | batch
  · exact (forwarder_parts .permit rfl (by decide +kernel) single frame).2
  · exact (forwarder_parts .permitBatch rfl (by decide +kernel) (List.mem_singleton.mp batch) frame).2

/-- **The Permit2 forwarders store nothing to `nextTokenId`**: they store nothing. -/
theorem permit2_sparesNextId :
    PosmSparesNextIdOn (· ∈ [Entry.permit.selector, Entry.permitBatch.selector]) := by
  intro F member frame _
  rcases List.mem_cons.mp member with single | batch
  · exact sparesNextId_of_noSStore (forwarder_parts .permit rfl (by decide +kernel) single frame).1
  · exact sparesNextId_of_noSStore
      (forwarder_parts .permitBatch rfl (by decide +kernel) (List.mem_singleton.mp batch) frame).1

/-- **The Permit2 forwarders spare every record**: they store nothing. -/
theorem permit2_sparesRecord :
    PosmSparesRecordOn (· ∈ [Entry.permit.selector, Entry.permitBatch.selector]) := by
  intro F member frame ref t _ _
  rcases List.mem_cons.mp member with single | batch
  · exact sparesRecord_of_noSStore (forwarder_parts .permit rfl (by decide +kernel) single frame).1 ref t
  · exact sparesRecord_of_noSStore
      (forwarder_parts .permitBatch rfl (by decide +kernel) (List.mem_singleton.mp batch) frame).1 ref t

/-- **The residual B2g split**, for any property of frames: the two forwarders and the
initializer. -/
theorem residual_of_parts {P : Frame.Run.Node → Prop}
    (forwarders : ∀ F : Frame.Run.Node,
      entrySelector F ∈ [Entry.permit.selector, Entry.permitBatch.selector] → P F)
    (initializer : ∀ F : Frame.Run.Node, entrySelector F = Entry.initializePool.selector → P F) :
    ∀ F : Frame.Run.Node, entrySelector F ∈ residualB2gSelectors → P F := by
  intro F member
  simp only [residualB2gSelectors, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with single | batch | init
  · exact forwarders F (by rw [single]; exact List.mem_cons_self)
  · exact forwarders F (by rw [batch]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact initializer F init

/-- The whole B2g row from the pool initializer's rules alone. -/
theorem other_entry_rules_of_initializePool
    (initializer : PosmFrameRulesOn (· = Entry.initializePool.selector)) :
    PosmFrameRulesOn OtherEntry :=
  other_entry_rules_of_residual (residual_of_parts permit2_frame_rules initializer)

/-- The whole B2g row is quiet once the pool initializer is. -/
theorem other_entry_quiet_of_initializePool
    (initializer : PosmQuietOn (· = Entry.initializePool.selector)) : PosmQuietOn OtherEntry :=
  other_entry_quiet_of_residual (residual_of_parts permit2_quiet initializer)

end Blanc.V4.Proof
