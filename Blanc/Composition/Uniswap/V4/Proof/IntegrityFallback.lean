import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PositionManager.FallbackDispatch
import Blanc.Composition.Uniswap.V4.Proof.IntegrityStoreFree

/-! # Integrity on the position manager's revert and receive paths -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.FallbackDispatch

private theorem fallback_selector_bound (cd : Bytes) : calldataSelector cd < 2 ^ 32 := by
  let padded : Bytes := (cd ++ List.replicate 4 0).take 4
  have width : padded.length = 4 := by
    simp only [padded, List.length_take, List.length_append, List.length_replicate]
    omega
  obtain ⟨a, b, c, d, word⟩ := List.length_eq_four.mp width
  change padded.toU256.toNat < _
  rw [word]
  change (Bytes.toU256.go 0 0 0 0 [0, 0, 0, 0, a, b, c, d]).toNat < _
  rw [Bytes.toU256_go_eight, UInt64.ofBytes_eq_halves]
  have widen (v : UInt32) : v.toUInt64.toNat = v.toNat := rfl
  simpa only [widen, show UInt32.ofBytes 0 0 0 0 = 0 from rfl, U256.toNat, U128.toNat,
    show (0 : UInt32).toUInt64 <<< 32 = 0 from rfl, UInt64.zero_or, Nat.zero_shiftLeft, Nat.zero_or,
    show (0 : UInt64).toNat = 0 from rfl] using UInt32.toNat_lt (UInt32.ofBytes a b c d)

/-- **A frame entered with an unrecognized selector** runs only quiet instructions: no store and no
message operation. -/
theorem fallback_quiet {F : Frame.Run.Node} (absent : entrySelector F ∉ dispatchedSelectors)
    (frame : PosmFrame F) :
    ∀ w ∈ Frame.Run.spine F.run, Blanc.Lift.UniswapV4.PositionManager.ViewSites.quiet
      (w.start.context.code.getOp w.start.pc) = true := by
  have bound := fallback_selector_bound F.start.context.calldata
  have selector := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector
    (n := entrySelector F) rfl bound
  exact fun w member =>
    fallback_spine absent bound frame.code frame.entered.pc frame.entered.stack selector member

/-- **Every unrecognized selector is quiet**: no transient write, no call at all. -/
theorem fallback_entries_quiet : PosmQuietOn (· ∉ dispatchedSelectors) := by
  intro F absent frame
  have quiet := fallback_quiet absent frame
  refine ⟨(fun w hw op => by have h := quiet w hw; rw [op] at h; cases h), ?_⟩
  intro w _ hw spawn _
  obtain ⟨_, op⟩ := nodeSpawn_getOp spawn
  have h := quiet w hw
  rw [op] at h
  cases h

/-- Every unrecognized selector, including zero on the empty-calldata receive path, satisfies
the storage, protected-call and lock rules. -/
theorem fallback_frame_rules : PosmFrameRulesOn (· ∉ dispatchedSelectors) := by
  intro F absent frame _static _sized
  have quiet := fallback_quiet absent frame
  obtain ⟨noTransient, sends⟩ := fallback_entries_quiet F absent frame
  obtain ⟨shape, stores⟩ := frame_rules_without_stores (F := F)
    (fun w hw op => by have h := quiet w hw; rw [op] at h; cases h) noTransient sends
  exact ⟨shape, fun ref t a _ => stores ref t a⟩

end Blanc.V4.Proof
