import Blanc.Chain.CodeHistoryRoute
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PositionManager.MulticallSites
import Blanc.Composition.Uniswap.V4.Proof.IntegrityStoreFree

/-! # Position integrity in the multicall wrapper

A delegated child retains the position manager as its recipient. The wrapper's own
instructions perform no stores. Its lock therefore changes only across a child, and the
frame rule's lock premise supplies equality across precisely those edges.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.MulticallSites

/-- The wrapper stores no word, writes no transient word, and calls only itself. -/
private theorem multicall_parts {F : Frame.Run.Node} (member : entrySelector F ∈ rowB2h)
    (frame : PosmFrame F) :
    (∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore))) ∧
      NoTStore F ∧ SendsNoLiquidityAction F := by
  have selector : entrySelector F = selMulticall := List.mem_singleton.mp member
  have numeric : selMulticall = 0xac9650d8 := by decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector
    (n := 0xac9650d8) (selector.trans numeric) (by decide)
  have selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = sel := word
  have permitted := fun (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) =>
    multicall_spine frame.code frame.entered.pc frame.entered.stack selected hx
  refine ⟨(fun w hw op => by have h := permitted w hw; rw [op] at h; cases h),
    (fun w hw op => by have h := permitted w hw; rw [op] at h; cases h), ?_⟩
  refine sendsNoLiquidityAction_of_offManager fun c s hc spawn => ?_
  have op := (multicall_spawn frame.code frame.entered.pc frame.entered.stack selected hc spawn).1
  obtain ⟨p, actual⟩ := message_spawn_of_nodeSpawn op spawn
  have ctx := spine_context_of_mem hc
  have same := delegatecall_spawn_recipient (by rw [ctx]; exact frame.noStateGas) actual
  rw [same, ctx, (beq_iff_eq.mp frame.runsAs : F.start.context.recipient = Posm.addr)]
  decide

/-- The wrapper satisfies the integrity frame rules for every invocation of `multicall(bytes[])`. -/
theorem multicall_frame_rules : PosmFrameRulesOn (· ∈ rowB2h) := by
  intro F member frame _static _sized
  obtain ⟨noPersistent, noTransient, sends⟩ := multicall_parts member frame
  obtain ⟨shape, stores⟩ := frame_rules_without_stores (F := F) noPersistent noTransient sends
  exact ⟨shape, fun ref t a _ => stores ref t a⟩

/-- **Row B2h stores nothing to `nextTokenId`**: the wrapper stores nothing. -/
theorem multicall_sparesNextId : PosmSparesNextIdOn (· ∈ rowB2h) :=
  fun _ member frame _ => sparesNextId_of_noSStore (multicall_parts member frame).1

/-- **Row B2h spares every record**: the wrapper stores nothing. -/
theorem multicall_sparesRecord : PosmSparesRecordOn (· ∈ rowB2h) :=
  fun _ member frame ref t _ _ => sparesRecord_of_noSStore (multicall_parts member frame).1 ref t

/-- **Row B2h is quiet**: the wrapper writes no transient word and calls only itself. -/
theorem multicall_quiet : PosmQuietOn (· ∈ rowB2h) :=
  fun _ member frame => (multicall_parts member frame).2

end Blanc.V4.Proof
