import Blanc.Composition.Uniswap.V4.Usdc.MainnetAllowance
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderJointAdmin

/-! # USDC allowances from signed opening calls

The three signed opening calls and the admin account readings supply the
global admin and upgrade-window facts for the same history. -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows PlacePoints WindowAssembly
  UpgraderCarry UpgraderJointAdmin UpgraderPhase AdminHistory AdminForks

variable {hist : History} {n0 : Nat}

theorem windows_from_readings
    (cfg : hist.cfg = mainnetChainConfig)
    (windows : UsdcWindowReadings hist n0 mainnetCodeOf liftedUpgraderCode)
    (time : (hist.runs[proxyTo - n0]'windows.covers.2).block.header.timestamp ≤ 1737649007)
    (seed : UsdcSeedAt hist (proxyFrom - n0))
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0))
    (noAdminCreation : NoCreationAtAdmin hist) (openings : OpeningCalls hist n0)
    (admin : CodeAtBlockEnd hist (proxyFrom - n0) usdcAdmin .empty) :
    UsdcImplTrack hist n0 mainnetCodeOf ∧
      UsdcWindowPremisesR hist n0 mainnetCodeOf liftedUpgraderCode ∧
      UpgraderWindowFacts hist n0 liftedUpgraderCode := by
  have forks := mainnetForksInRange cfg windows.numbered windows.covers.2 time
  have scope := mainnet_underUsdcForks cfg windows.numbered windows.covers (by
    intro r found
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp found
    exact Nat.lt_of_le_of_lt time (by decide))
  obtain ⟨track, phases, roots⟩ := usdcImplTrack_and_admin_of_reads hist
    (History.mainnet_forksSatisfy hist cfg) n0 mainnetCodeOf mainnetCodes windows
    (mainnetAssemblyInputs seed forks apart) scope noAdminCreation openings admin mainnet_admin_miss
  exact ⟨track, roots, liftedWindowFacts_of_phase phases⟩

/-- No spender has an allowance at the end of the creation block. -/
theorem noAllowance_from_openings
    (cfg : hist.cfg = mainnetChainConfig)
    (windows : UsdcWindowReadings hist n0 mainnetCodeOf liftedUpgraderCode)
    (time : (hist.runs[proxyTo - n0]'windows.covers.2).block.header.timestamp ≤ 1737649007)
    (seed : UsdcSeedAt hist (proxyFrom - n0))
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0))
    (noAdminCreation : NoCreationAtAdmin hist) (openings : OpeningCalls hist n0)
    (admin : CodeAtBlockEnd hist (proxyFrom - n0) usdcAdmin .empty)
    (listed : UsdcListedApart usdcSeedPres) (sep : OnFrames hist n0 AllowanceApart)
    (noCreate : NoEarlierCreation hist)
    (initial : CodeAtBlockEnd hist (proxyFrom - n0) manager .empty)
    (last : NonceAtBlockEnd hist (proxyTo - 1 - n0) manager 0)
    (sig : OnFrames hist n0 (fun F => ¬ RecoveredTo F manager))
    (creation : CreationTraffic hist n0) :
    NoAllowanceAt usdcBook hist (proxyTo - n0) := by
  obtain ⟨-, W, U⟩ := windows_from_readings cfg windows time seed apart noAdminCreation openings admin
  exact noAllowance_from_reads cfg W.toUsdcWindowPremises time seed apart U listed sep noCreate
    initial last sig creation

end Blanc.V4.Usdc.Books
