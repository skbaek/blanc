import Blanc.Composition.Uniswap.V4.Usdc.UpgraderWindowPhase

/-! # The implementation track and the phases of all three USDC windows

The four gaps supply the seeds to the three joint window proofs. Each window then supplies
the code and storage that seed its following gap.
-/

namespace Blanc.V4.Usdc.UpgraderJointAssembly

open Jaune Blanc.Chain Blanc.Chain.PlaceCarry Blanc.V4.Usdc Blanc.V4.Usdc.ProxyWindows
  Blanc.V4.Usdc.WindowAssembly Blanc.V4.Usdc.UpgraderCarry Blanc.V4.Usdc.UpgraderPhase
  Blanc.V4.Usdc.UpgraderWindowPhase

/-- The implementation track and each window's phase for the three lifted upgraders.
The actual window seeds come from the preceding gaps of the same history. -/
theorem usdcImplTrack_and_windowPhases (hist : History) (hcov : hist.ForksSatisfy HistoryFork) (n0 : Nat)
    (codeOf : Address → ByteArray) (codes : UsdcCodes)
    (W : UsdcWindowPremisesR hist n0 codeOf liftedUpgraderCode)
    (I : UsdcAssemblyInputs hist n0 codeOf codes) (miss : ∀ v, UsdcAdminSelectorsMiss codes v) :
    UsdcImplTrack hist n0 codeOf ∧ ∀ w ∈ usdcWindows,
      WindowPhase hist (w.opens - n0) (w.closes - n0) w (liftedUpgraderCode w) := by
  refine usdcImplTrack_of_seeded_windows hist hcov n0 codeOf liftedUpgraderCode codes
    W.toUsdcWindowPremises I ?_
  intro w hw members hMem hLib hImpl seed
  exact window_phase_and_stretch W I hcov hw hMem hLib hImpl (liftedUpgraderCode_long w) miss seed

end Blanc.V4.Usdc.UpgraderJointAssembly
