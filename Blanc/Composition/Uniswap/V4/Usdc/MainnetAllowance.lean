import Blanc.Composition.Uniswap.V4.Usdc.ManagerHistory
import Blanc.Composition.Uniswap.V4.Usdc.UpgraderJointAssembly

/-! # Manager allowances across the three mainnet USDC upgrades

The implementation dispatchers miss each proxy administration selector.
This supplies the final runtime input for the joint window proof.
The window record still includes the administrative and upgrader conduct. -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows PlacePoints WindowAssembly
  UpgraderCarry UpgraderJointAssembly UpgraderPhase

variable {hist : History} {n0 : Nat}

theorem mainnet_admin_miss (v : UsdcVersion) : UsdcAdminSelectorsMiss mainnetCodes v := by
  cases v with
  | v1 => exact v1_admin_miss rfl
  | v2 => exact v2_admin_miss rfl
  | v21 => exact v21_admin_miss rfl
  | v22 => exact v22_admin_miss rfl

theorem mainnet_window_facts
    (cfg : hist.cfg = mainnetChainConfig)
    (windows : UsdcWindowPremisesR hist n0 mainnetCodeOf liftedUpgraderCode)
    (time : (hist.runs[proxyTo - n0]'windows.covers.2).block.header.timestamp ≤ 1737649007)
    (seed : UsdcSeedAt hist (proxyFrom - n0))
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0)) :
    UpgraderWindowFacts hist n0 liftedUpgraderCode := by
  have forks := mainnetForksInRange cfg windows.numbered windows.covers.2 time
  have inputs := mainnetAssemblyInputs seed forks apart
  exact liftedWindowFacts_of_phase (usdcImplTrack_and_windowPhases hist
    (History.mainnet_forksSatisfy hist cfg) n0 mainnetCodeOf mainnetCodes windows inputs
    mainnet_admin_miss).2

/-- No spender has an allowance at the end of the creation block. -/
theorem noAllowance_mainnet
    (cfg : hist.cfg = mainnetChainConfig)
    (windows : UsdcWindowPremisesR hist n0 mainnetCodeOf liftedUpgraderCode)
    (time : (hist.runs[proxyTo - n0]'windows.covers.2).block.header.timestamp ≤ 1737649007)
    (seed : UsdcSeedAt hist (proxyFrom - n0))
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0))
    (listed : UsdcListedApart usdcSeedPres) (sep : OnFrames hist n0 AllowanceApart)
    (noCreate : NoEarlierCreation hist)
    (initial : CodeAtBlockEnd hist (proxyFrom - n0) manager .empty)
    (last : NonceAtBlockEnd hist (proxyTo - 1 - n0) manager 0)
    (sig : OnFrames hist n0 (fun F => ¬ RecoveredTo F manager))
    (creation : CreationTraffic hist n0) :
    NoAllowanceAt usdcBook hist (proxyTo - n0) :=
  noAllowance_from_reads cfg windows.toUsdcWindowPremises time seed apart
    (mainnet_window_facts cfg windows time seed apart) listed sep noCreate initial last sig creation

end Blanc.V4.Usdc.Books
