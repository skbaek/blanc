import Blanc.Composition.Uniswap.V4.Usdc.V2Classified
import Blanc.Composition.Uniswap.V4.Usdc.LinkedLibrary
import Blanc.Composition.Uniswap.V4.Usdc.V1Implementation

/-! # USDC implementation storage obligations for the historical proxy walk -/

namespace Blanc.V4.Usdc

/-- Every implementation store, including a store on an interrupted path. -/
theorem mainnetClassified (v : UsdcVersion) : UsdcStoresClassified mainnetCodes v := by
  cases v with
  | v1 => exact v1_classified rfl
  | v2 => exact v2_classified rfl
  | v21 => exact v21_classified rfl
  | v22 => exact v22_classified rfl

theorem mainnetSlotsUntouched (v : UsdcVersion) : UsdcSlotsUntouched mainnetCodes v :=
  (mainnetClassified v).proxy.1

theorem mainnetStoresKeepWellFormed (v : UsdcVersion) : UsdcStoresKeepWellFormed mainnetCodes v :=
  (mainnetClassified v).proxy.2

theorem mainnetDelegatesOnly (v : UsdcVersion) : UsdcDelegatesOnly mainnetCodes v := by
  by_cases latest : v = .v22
  · subst v
    exact mainnetV22DelegatesOnly
  · exact earlyDelegatesOnly v latest

end Blanc.V4.Usdc
