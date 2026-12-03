import Blanc.Uniswap.V4.Review.SolvencyProposed
import Blanc.Uniswap.V4.Review.SolvencyProposedV3
import Blanc.Uniswap.V4.Review.SolvencyProposedV4
import Blanc.Uniswap.V4.Review.SurfaceCheck

/-!
# The solvency headline: the machine check of its surface

Beside `SolvencyProposed.lean`, which holds the statements. The check is defined in
`SurfaceCheck.lean`. What is proved toward a direct proof of these statements is in
`TreePrototype.lean`; what was proved about the fourth form is in `SolvencyProposedV4Proofs.lean`.
-/

#assert_surface_clean Blanc.V4.Headline.v4_solvent_headline
#assert_surface_clean Blanc.V4.Headline.v4_solvent_ether_headline

#assurance_surface Blanc.V4.Headline.v4_solvent_headline
#assurance_surface Blanc.V4.Headline.v4_solvent_ether_headline

-- For comparison: the fourth form, and the frozen statement.
#assurance_surface Blanc.V4.HeadlineV4.v4_solvent_headline
#assurance_surface Blanc.V4.v4_solvent

/-- The headline's fork premise is the one the existing proof library takes (`History.Covered`,
over `Blanc.Chain.forks`), by unfolding. The headline states it with the manager's own list so
that its surface does not pass through the contract-neutral library's name for it. -/
theorem underManagerForks_iff (hist : Jaune.History) :
    Blanc.V4.Headline.UnderManagerForks hist ↔ hist.Covered := Iff.rfl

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
run (`Frame.Run`, with how a caller resumes), a top-level call (`Root`), and how a block's
top-level calls are collected. Pinned: the file fails if either list changes. -/

/--
info: Jaune.Block.BodyRecord.roots Jaune.Body.OperationResult.enteredRoot Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Root Jaune.Root.ofEntry Jaune.Root.settled Jaune.TopLevel.Result.enteredRoot Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_solvent_headline

/--
info: Jaune.Block.BodyRecord.roots Jaune.Body.OperationResult.enteredRoot Jaune.Frame.Run Jaune.Frame.Run.End Jaune.Frame.Run.canonical Jaune.Frame.Run.ofFueled Jaune.Root Jaune.Root.ofEntry Jaune.Root.settled Jaune.TopLevel.Result.enteredRoot Jaune.resumeCaller
-/
#guard_msgs in
#frame_run_names Blanc.V4.Headline.v4_solvent_ether_headline

/-! The check bites: it fails on the frozen statement and on the third form. `#guard_msgs` keeps
this file green only while they do fail. -/

/--
error: the assurance surface of Blanc.V4.v4_solvent reaches 6 of the 6 point-list names and 7 of the 21 view names
-/
#guard_msgs in
#assert_surface_clean Blanc.V4.v4_solvent

/--
error: the assurance surface of Blanc.V4.HeadlineV3.v4_solvent_headline reaches 0 of the 6 point-list names and 13 of the 21 view names
-/
#guard_msgs in
#assert_surface_clean Blanc.V4.HeadlineV3.v4_solvent_headline
