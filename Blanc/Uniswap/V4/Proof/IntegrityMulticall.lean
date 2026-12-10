import Blanc.Chain.CodeHistoryRoute
import Blanc.Chain.SpineInvariant
import Blanc.Lift.SpineTransient
import Blanc.Lift.UniswapV4.PoolManager.SwapKeyHashed
import Blanc.Lift.UniswapV4.PositionManager.MulticallSites
import Blanc.Uniswap.V4.Proof.IntegrityInterface

/-! # Position integrity in the multicall wrapper

A delegated child retains the position manager as its recipient. The wrapper's own
instructions perform no stores. Its lock therefore changes only across a child, and the
frame rule's lock premise supplies equality across precisely those edges.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager.MulticallSites

/-- The wrapper satisfies the integrity frame rules for every invocation of `multicall(bytes[])`. -/
theorem multicall_frame_rules : PosmFrameRulesOn (· ∈ rowB2h) := by
  intro F member frame _stops _static _sized
  have selector : entrySelector F = selMulticall := List.mem_singleton.mp member
  have numeric : selMulticall = 0xac9650d8 := by decide +kernel
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector
    (n := 0xac9650d8) (selector.trans numeric) (by decide)
  have selected : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = sel := word
  have permitted := fun (x : Frame.Run.Node) (hx : x ∈ Frame.Run.spine F.run) =>
    multicall_spine frame.code frame.entered.pc frame.entered.stack selected hx
  have noStore (w : Frame.Run.Node) (slot : Nat) (h : StoreTo F w slot) : False := by
    have allow := permitted w h.1
    rw [h.2.1.1] at allow
    cases allow
  have offManager (c : Frame.Run.Node) (s : Spawn) (hc : c ∈ Frame.Run.spine F.run)
      (spawn : nodeSpawn c = some s) : s.child.message.context.recipient ≠ manager := by
    have op := (multicall_spawn frame.code frame.entered.pc frame.entered.stack selected hc spawn).1
    obtain ⟨p, actual⟩ := message_spawn_of_nodeSpawn op spawn
    have ctx := spine_context_of_mem hc
    have same := delegatecall_spawn_recipient (by rw [ctx]; exact frame.noStateGas) actual
    rw [same, ctx, (beq_iff_eq.mp frame.runsAs : F.start.context.recipient = Posm.addr)]
    decide
  constructor
  · constructor
    · intro t c s hc spawn toManager
      exact (offManager c s hc spawn toManager).elim
    · intro c s hc spawn toManager
      exact (offManager c s hc spawn toManager).elim
    · intro kept m hm _
      apply spine_all_of_edges (P := fun w => locker w = locker (nodeWorldN F)) rfl _ m hm
      intro w hw n next previous
      by_cases spawned : IsCallNode w = true
      · exact (kept w hw spawned n next).trans previous
      · have noTransient : w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .tstore)) := by
          intro stored
          have allow := permitted w hw
          rw [stored] at allow
          cases allow
        have unchanged := quiet_parentNext_transient (Bool.eq_false_iff.mpr spawned) next noTransient
        apply Eq.trans _ previous
        unfold locker tload
        rw [unchanged]
  · intro ref t a _
    constructor
    · intro w stored
      exact (noStore w _ stored).elim
    · intro w stored
      exact (noStore w _ stored).elim
    · intro w stored
      exact (noStore w _ stored).elim
    · intro w stored
      exact (noStore w _ stored).elim
    · intro w stored
      exact (noStore w _ stored).elim
    · intro w j _ stored
      exact (noStore w _ stored).elim

end Blanc.V4.Proof
