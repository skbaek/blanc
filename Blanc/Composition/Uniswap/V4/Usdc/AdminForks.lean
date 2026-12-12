import Blanc.Chain.CodelessSpan
import Blanc.Composition.Uniswap.V4.Usdc.FrameInterface
import Blanc.Composition.Uniswap.V4.Usdc.ProxyWindows

/-! # The USDC admin span precedes EIP-7702 on the mainnet schedule -/

namespace Blanc.V4.Usdc.AdminForks

open Jaune Blanc.Chain Blanc.V4.Headline Blanc.V4.Usdc.ProxyWindows Blanc.V4.Usdc

/-- The authenticated header of the final block reports a timestamp before Prague. -/
def ProxyToBeforePrague (hist : History) (n0 : Nat) : Prop :=
  ∀ r, hist.runs[proxyTo - n0]? = some r → r.block.header.timestamp < mainnetPragueTimestamp

/-- All recorded blocks on the USDC span use a fork in the USDC route's scope. -/
def UnderUsdcForks (hist : History) : Prop :=
  ∀ r ∈ hist.runs, proxyFrom ≤ r.block.header.number → r.block.header.number ≤ proxyTo →
    UsdcForkScope r.fork

private theorem proxyTo_prePrague_ceiling :
    mainnetChainConfig.forkAt proxyTo (mainnetPragueTimestamp - 1) = .ok .cancun := rfl

private theorem scope_of_scheduled_fork :
    ∀ f, f ∈ mainnetChainConfig.activations.map (·.fork) → f.index ≤ Fork.cancun.index →
      UsdcForkScope f := by
  intro f
  unfold UsdcForkScope
  cases f <;> decide

/-- Mainnet's history and the final header reading select forks in the USDC scope for the full
span. The earlier timestamps are bounded by the final timestamp in the accepted history. -/
theorem mainnet_underUsdcForks {hist : History} {n0 : Nat}
    (hcfg : hist.cfg = mainnetChainConfig) (numbered : Numbered hist n0)
    (covers : n0 ≤ proxyFrom ∧ proxyTo - n0 < hist.runs.length)
    (hend : ProxyToBeforePrague hist n0) : UnderUsdcForks hist := by
  intro r hr _ hmax
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
  have hn := numbered i hi
  have hs : n0 ≤ proxyTo := covers.1.trans (by decide)
  have hle : i ≤ proxyTo - n0 := by omega
  have hts := history_timestamp_le hist hle covers.2
  have hbefore := hend _ (List.getElem?_eq_getElem covers.2)
  have ht : hist.runs[i].block.header.timestamp ≤ mainnetPragueTimestamp - 1 := by omega
  have hfork := (congrArg (fun cfg : ChainConfig =>
    cfg.forkAt hist.runs[i].block.header.number hist.runs[i].block.header.timestamp) hcfg.symm).trans
    hist.runs[i].forkAt_eq
  exact scope_of_scheduled_fork _ (ChainConfig.forkAt_mem hfork)
    (ChainConfig.forkAt_index_mono hmax ht hfork proxyTo_prePrague_ceiling)

/-- In the derived scope there is no state gas or delegation and neither USDC nor its admin
is a precompile. -/
theorem usdcForkScope_admin_rules {f : Fork} (h : UsdcForkScope f) :
    f.ruleSet.stateGas = none ∧ f.ruleSet.delegationEnabled = false ∧
      ¬ f.ruleSet.isPrecompile usdcAdmin ∧ ¬ f.ruleSet.isPrecompile usdc := by
  simp only [UsdcForkScope, usdcForks, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, by decide, by decide⟩

end Blanc.V4.Usdc.AdminForks
