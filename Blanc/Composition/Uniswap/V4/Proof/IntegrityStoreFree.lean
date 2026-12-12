import Blanc.Chain.SpineInvariant
import Blanc.Lift.SpineTransient
import Blanc.Composition.Uniswap.V4.Proof.IntegrityQuiet

/-! # Integrity of position-manager frames without storage writes -/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift

/-- **The shape of a frame without transient stores**: its calls to the pool manager need only
exclude the two selectors named in the integrity statement. -/
theorem frame_shape_of_calls {F : Frame.Run.Node}
    (noTransient : ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .tstore)))
    (safeCall : ∀ c s, c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
      s.child.message.context.recipient = manager →
        calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
        calldataSelector s.child.message.context.calldata ≠ selUnlockSent) :
    PosmFrameShape F := by
  constructor
  · intro t c s hc spawn toManager selector
    exact ((safeCall c s hc spawn toManager).1 selector).elim
  · intro c s hc spawn toManager selector
    exact ((safeCall c s hc spawn toManager).2 selector).elim
  · intro kept m hm _
    apply spine_all_of_edges (P := fun w => locker w = locker (nodeWorldN F)) rfl _ m hm
    intro w hw n next previous
    by_cases spawned : IsCallNode w = true
    · exact (kept w hw spawned n next).trans previous
    · have unchanged := quiet_parentNext_transient (Bool.eq_false_iff.mpr spawned) next (noTransient w hw)
      apply Eq.trans _ previous
      unfold locker tload
      rw [unchanged]

/-- A store-free frame satisfies the storage and lock rules. Its calls to the pool manager
need only exclude the two selectors named in the integrity statement. -/
theorem frame_rules_without_stores {F : Frame.Run.Node}
    (noPersistent : ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .sstore)))
    (noTransient : ∀ w ∈ Frame.Run.spine F.run,
      w.start.context.code.getOp w.start.pc ≠ some (.next (.plain .tstore)))
    (safeCall : ∀ c s, c ∈ Frame.Run.spine F.run → nodeSpawn c = some s →
      s.child.message.context.recipient = manager →
        calldataSelector s.child.message.context.calldata ≠ selModifyLiquidity ∧
        calldataSelector s.child.message.context.calldata ≠ selUnlockSent) :
    PosmFrameShape F ∧ ∀ ref t a, PosmFrameStores F ref t a := by
  have noStore (w : Frame.Run.Node) (slot : Nat) (h : StoreTo F w slot) : False :=
    noPersistent w h.1 h.2.1.1
  refine ⟨frame_shape_of_calls noTransient safeCall, ?_⟩
  · intro ref t a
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
