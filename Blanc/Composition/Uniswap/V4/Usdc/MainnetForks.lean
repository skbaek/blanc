import Blanc.Chain.HistoryBlockContext
import Blanc.Uniswap.V4.Instance
import Blanc.Composition.Uniswap.V4.Usdc.MainnetAssembly

/-! # Restrict the USDC history to the forks through Cancun -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows PlacePoints WindowAssembly

variable {hist : History} {n0 : Nat}

private theorem throughCancun {number timestamp : Nat} {f : Fork}
    (hn : number ≤ proxyTo) (ht : timestamp ≤ 1737649007)
    (selected : mainnetChainConfig.forkAt number timestamp = .ok f) :
    UsdcForkScope f := by
  have bound := ChainConfig.forkAt_index_mono hn ht selected mainnet_creationBlock_fork
  have mem := mainnet_forkAt_mem selected
  simp only [mainnetHistoryForks, List.mem_cons, List.not_mem_nil, or_false] at mem
  unfold UsdcForkScope
  revert bound
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;> decide

/-- The timestamp at the manager's creation bounds all the earlier
execution forks once the history uses mainnet's configured schedule. -/
theorem mainnetForksInRange (cfg : hist.cfg = mainnetChainConfig) (numbers : Numbered hist n0)
    (inside : proxyTo - n0 < hist.runs.length)
    (time : hist.runs[proxyTo - n0].block.header.timestamp ≤ 1737649007) :
    MainnetForksInRange hist n0 := by
  intro j r found _ upper root entered
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp found
  rw [execution_block entered (History.mainnet_forksSatisfy hist cfg _ (List.get_mem _ _))]
  have selected := hist.runs[j].forkAt_eq
  have actual := (congrArg (fun c : ChainConfig =>
    c.forkAt hist.runs[j].block.header.number hist.runs[j].block.header.timestamp) cfg.symm).trans selected
  exact throughCancun ((numbers j hj).le.trans upper)
    ((timestamp_le_of_index hist (i := j) (by omega) inside).trans time) actual

theorem mainnetImplTrack_of_creation {upgraderCode : UsdcWindow → ByteArray}
    (cfg : hist.cfg = mainnetChainConfig)
    (windows : UsdcWindowPremises hist n0 mainnetCodeOf upgraderCode)
    (time : (hist.runs[proxyTo - n0]'windows.covers.2).block.header.timestamp ≤ 1737649007)
    (seed : UsdcSeedAt hist (proxyFrom - n0))
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0))
    (facts : UpgraderWindowFacts hist n0 upgraderCode) :
    UsdcImplTrack hist n0 mainnetCodeOf :=
  mainnetImplTrack (History.mainnet_forksSatisfy hist cfg) seed
    (mainnetForksInRange cfg windows.numbered windows.covers.2 time) apart windows facts

end Blanc.V4.Usdc
