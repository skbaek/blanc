import Blanc.Composition.Uniswap.V4.Usdc.WindowAssembly
import Blanc.Composition.Uniswap.V4.Usdc.HistoricalMembers
import Blanc.Composition.Uniswap.V4.Usdc.MainnetStores

/-! # Mainnet runtimes for the USDC upgrade windows

The four implementation certificates and the library certificate supply
the code and store facts. The seed, historical fork range and separation
of hashed storage slots remain explicit inputs. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows PlacePoints WindowAssembly

variable {hist : History} {n0 : Nat}

/-- Forks of executions after the seed through the end of the proxy range. -/
def MainnetForksInRange (hist : History) (n0 : Nat) : Prop :=
  ∀ j r, hist.runs[j]? = some r → proxyFrom < n0 + j → n0 + j ≤ proxyTo →
    ∀ root ∈ r.body.executions, UsdcForkScope root.running.context.block.fork

theorem mainnetAssemblyInputs (seed : UsdcSeedAt hist (proxyFrom - n0))
    (forks : MainnetForksInRange hist n0)
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0)) :
    UsdcAssemblyInputs hist n0 mainnetCodeOf mainnetCodes where
  seed := seed
  codesOf := mainnetCodesOf
  libAddr := rfl
  memberCodes := mainnetMemberCodes
  proxyApart := mainnetProxyApart
  forks := forks
  hashedApart := apart
  delegatesOnly := mainnetDelegatesOnly
  libPersists := libraryPersists
  slotsUntouched := mainnetSlotsUntouched
  storesKeep := mainnetStoresKeepWellFormed

/-- The implementation track for all three windows, conditional on the
reader inputs and the upgraders' window facts. -/
theorem mainnetImplTrack {upgraderCode : UsdcWindow → ByteArray}
    (hcov : hist.ForksSatisfy HistoryFork) (seed : UsdcSeedAt hist (proxyFrom - n0))
    (forks : MainnetForksInRange hist n0)
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0))
    (windows : UsdcWindowPremises hist n0 mainnetCodeOf upgraderCode)
    (facts : UpgraderWindowFacts hist n0 upgraderCode) :
    UsdcImplTrack hist n0 mainnetCodeOf :=
  usdcImplTrack_of_inputs hist hcov n0 mainnetCodeOf upgraderCode mainnetCodes windows
    (mainnetAssemblyInputs seed forks apart) facts

end Blanc.V4.Usdc
