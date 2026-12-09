import Blanc.Uniswap.V4.Headline.Solvency
import Blanc.Uniswap.V4.Headline.SurfaceCheck

/-!
# The solvency statements: the machine check of what they reach

Beside `Headline/Solvency.lean`, which holds the statements. The check is defined in
`Headline/SurfaceCheck.lean`.
-/

#assert_surface_clean Blanc.V4.Headline.v4_solvent_given_honesty
#assert_surface_clean Blanc.V4.Headline.v4_solvent_ether_headline

#assurance_surface Blanc.V4.Headline.v4_solvent_given_honesty
#assurance_surface Blanc.V4.Headline.v4_solvent_ether_headline

-- For comparison: the earlier statement over the point list.
#assurance_surface Blanc.V4.v4_solvent

namespace Blanc.V4.Headline

open Jaune Blanc.Chain Blanc.V4

/-- `FreshManager` reads the state's storage directly; it is the condition the frozen `Fresh`
states through the world-level reader `sload`. -/
theorem freshManager_iff (s : State) :
    FreshManager s ↔
      (s.getCode manager = managerCode ∧
        ∀ k < 2 ^ 256, k = ownerSlot ∨ sload manager (stateWorld s) k = 0) := by
  have key : ∀ k, sload manager (stateWorld s) k = ((s.getStorage manager).get k.toU256).toNat :=
    fun _ => rfl
  unfold FreshManager
  refine and_congr_right fun _ => ⟨fun h k hk => ?_, fun h slot => ?_⟩
  · rcases h k.toU256 with h | h
    · exact .inl (by rw [← h, U256.toNat_toU256_of_lt hk])
    · exact .inr (by rw [key, h, U256.toNat_zero])
  · rcases h slot.toNat slot.toNat_lt with h | h
    · exact .inl h
    · refine .inr (U256.toNat_inj _ _ ?_)
      rw [key, toU256_toNat] at h
      rw [h, U256.toNat_zero]

end Blanc.V4.Headline

/-! What the headlines reach of Jaune's own vocabulary for one call's execution: the record of a
run (`Frame.Run`, with how a caller resumes), a top-level call (`TopLevel.Execution`), and how a block's
top-level calls are collected. Pinned: the file fails if either list changes. -/

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_solvent_given_honesty

/--
info: Jaune.Block.BodyRecord.executions Jaune.Body.OperationResult.execution? Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Frame.topLevelExecution? Jaune.TopLevel.Execution Jaune.TopLevel.Execution.outcome Jaune.TopLevel.Execution.run Jaune.TopLevel.Execution.settled Jaune.TopLevel.Result.execution? Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_solvent_ether_headline

/-! The check bites: it fails on the earlier statement over the point list. `#guard_msgs` keeps
this file green only while it does fail. -/

/--
error: the assurance surface of Blanc.V4.v4_solvent reaches 6 of the 6 point-list names and 7 of the 21 view names
-/
#guard_msgs in
#assert_surface_clean Blanc.V4.v4_solvent
