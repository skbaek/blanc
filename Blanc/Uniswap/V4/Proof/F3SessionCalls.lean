import Blanc.Uniswap.V4.Proof.F3SessionOperation

/-! # Backing and full fee counters at every manager call -/

namespace Blanc.V4.Proof

open Jaune Blanc.Lift Blanc.Chain Blanc.Chain.CallView Blanc.V4 Blanc.V4.Headline
open Blanc.Lift.UniswapV4.PoolManager

variable {v : SessionReading} {S : List Bytes} {F n m last x : Frame.Run.Node}
    {prev : Option Frame.Run.Node} {a b : Nat}

private theorem before_call_end (stop : SegEndN n m) (mem : x ∈ Frame.Run.spine n.run)
    (call : IsCallNode x = true) (different : x ≠ n) (ne : x ≠ m) :
    x ∈ Frame.Run.spine m.run := by
  rcases spine_mem_ordered mem stop.1 with before | after
  · rcases stop.2.2.2 x mem before ne with quiet | done
    · rw [call, Bool.true_or] at quiet
      cases quiet
    · exact (different done.1).elim
  exact after

/-- The call is the end of a funded segment, even when it immediately
starts another one. Both full counts are bounded in whole words by the
final count. -/
theorem FundedSpine.atCall (walk : FundedSpine v S F prev n a last b)
    (frame : ManagerFrame F) (mem : x ∈ Frame.Run.spine n.run)
    (call : IsCallNode x = true) (different : x ≠ n) :
    ∃ p lo i j, FundedSegment v S F p lo x i j ∧
      i / 2 ^ 256 ≤ j / 2 ^ 256 ∧ j / 2 ^ 256 ≤ b / 2 ^ 256 := by
  induction walk with
  | @finish prev n m a b segment done =>
    by_cases ne : x = m
    · subst x
      exact ⟨_, _, _, _, segment, segment.move.carry_le (SessionFunds.counter segment.entry), le_rfl⟩
    have after := before_call_end segment.stop mem call different ne
    have terminal : m.parentNext = none := by
      rcases m with ⟨r, out, run⟩
      cases run <;> first | rfl | cases done
    rw [spine_of_parentNext_none terminal, List.mem_singleton] at after
    exact (ne after).elim
  | @next prev n m u last a b d e segment edge resume tail ih =>
    by_cases ne : x = m
    · subst x
      refine ⟨_, _, _, _, segment, segment.move.carry_le (SessionFunds.counter segment.entry),
        le_trans ?_ tail.result.2.1⟩
      cases resume with
      | immediate | rolledBack => exact le_rfl
      | committed _ _ _ le => exact le
    have after := before_call_end segment.stop mem call different ne
    rcases edge with ⟨rfl, _⟩ | ⟨next, ran⟩
    · exact ih after ne
    rw [spine_of_parentNext_some next, List.mem_cons] at after
    apply ih (after.resolve_left ne)
    intro same
    subst x
    have member := mem_spine_trans segment.start.mem segment.stop.1
    rw [solvency_resumeNotCall F frame m member (isRanCall_isCallNode ran).1 u next] at call
    cases call

/-- A locked exit with no pending outer adjustment rules out even a
temporary wrap at the manager's earlier call boundaries. -/
theorem FundedSpine.lockedCalls (walk : FundedSpine v S F none F a last b)
    (frame : ManagerFrame F) (clear : v.pending = 0) (locked : Locked (nodeWorldN last)) :
    protocolFeesAccrued (nodeWorldN last) v.currency = b ∧
    ∀ x ∈ Frame.Run.spine F.run, IsCallNode x = true →
      ∃ p lo i j, FundedSegment v S F p lo x i j ∧
        protocolFeesAccrued (nodeWorldN lo) v.currency = i ∧
        protocolFeesAccrued (nodeWorldN x) v.currency = j := by
  have funds := walk.result.2.2
  rw [clear] at funds
  have exit := funds.locked locked (v.small _)
  have small : b < 2 ^ 256 := by rw [← exit]; exact sload_lt _ _ _
  refine ⟨exit, ?_⟩
  intro x mem call
  have different : x ≠ F := by
    intro same
    rw [same, managerFrame_entry_not_call frame] at call
    cases call
  obtain ⟨p, lo, i, j, segment, ij, jb⟩ := walk.atCall frame mem call different
  have top := Nat.div_eq_of_lt small
  have low : j < 2 ^ 256 := by omega
  have prior : i < 2 ^ 256 := by omega
  exact ⟨p, lo, i, j, segment, (SessionFunds.counter segment.entry).trans (Nat.mod_eq_of_lt prior),
    (SessionFunds.counter segment.boundary).trans (Nat.mod_eq_of_lt low)⟩

end Blanc.V4.Proof
