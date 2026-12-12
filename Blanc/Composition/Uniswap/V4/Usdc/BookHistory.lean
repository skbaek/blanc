import Blanc.Composition.Uniswap.V4.Usdc.BookCarry
import Blanc.Composition.Uniswap.V4.Usdc.MainnetForks

/-! # Storage preservation across all three USDC upgrade windows -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows PlacePoints WindowAssembly

variable {hist : History} {n0 : Nat} {upgraderCode : UsdcWindow → ByteArray}

/-- Implementation frames reached after the seed through the creation block. -/
def OnFrames (hist : History) (n0 : Nat) (test : Frame.Run.Node → Prop) : Prop :=
  ∀ root, RootsIn hist (proxyFrom + 1 - n0) (proxyTo - n0) root →
    ∀ u ∈ root.run.visits, u.frameStart = true → u.node.start.context.recipient = usdc →
      ∀ v, UsdcFrame mainnetCodes v u.node.start.context.block.fork u.node → test u.node

def AllowanceApart (F : Frame.Run.Node) : Prop :=
  ∀ b, UsdcFrameApart F
    [(mapPre (addrWord manager) 10, 0), (usdcAllowancePre manager b, 0)]

/-- Every block after the seed has a setup justified by its stretch.
The last block of an upgrade window is included. -/
theorem through_ready (hcov : hist.ForksSatisfy HistoryFork)
    (windows : UsdcWindowPremises hist n0 mainnetCodeOf upgraderCode)
    (I : UsdcAssemblyInputs hist n0 mainnetCodeOf mainnetCodes)
    (U : UpgraderWindowFacts hist n0 upgraderCode)
    {Q : Storage → Prop}
    (initial : ∀ h : proxyFrom - n0 < hist.runs.length,
      Q (hist.runs[proxyFrom - n0].post.state.get usdc).storage)
    (steps : ∀ i r, hist.runs[i]? = some r → proxyFrom < n0 + i → n0 + i ≤ proxyTo →
      ∀ k e S, Ready hist n0 r k e S → HistoryFork r.fork →
      Q (r.parent.state.get usdc).storage → Q (r.post.state.get usdc).storage) :
    ∀ j (inside : j < hist.runs.length), proxyFrom ≤ n0 + j → n0 + j ≤ proxyTo →
      Q (hist.runs[j].post.state.get usdc).storage := by
  have built := (track_and_blocks hist hcov n0 _ _ _ windows I U).2
  have start := windows.covers.1
  intro j inside lower upper
  have le : proxyFrom - n0 ≤ j := by omega
  clear lower
  induction j, le using Nat.le_induction with
  | base => exact initial inside
  | succ j hj ih =>
    have found := List.getElem?_eq_getElem inside
    have after : proxyFrom < n0 + (j + 1) := by omega
    obtain ⟨k, e, S, P, main, mapping, addresses, final, parent, roots⟩ :=
      built _ after upper _ (by rw [Nat.add_sub_cancel_left]; exact found)
    refine steps _ _ found after upper k e S ⟨P, main, mapping, addresses, final, parent, roots⟩
      (hcov _ (List.get_mem _ _)) ?_
    rw [← CallView.consecutive_block_boundary hist.isHistory j inside]
    exact ih (by omega) (by omega)

theorem through_windows (hcov : hist.ForksSatisfy HistoryFork)
    (windows : UsdcWindowPremises hist n0 mainnetCodeOf upgraderCode)
    (I : UsdcAssemblyInputs hist n0 mainnetCodeOf mainnetCodes)
    (U : UpgraderWindowFacts hist n0 upgraderCode)
    (listed : UsdcListedApart usdcSeedPres) {Q : Storage → Prop}
    (reads : RespectsKeys BookKey Q)
    (initial : ∀ h : proxyFrom - n0 < hist.runs.length,
      Q (hist.runs[proxyFrom - n0].post.state.get usdc).storage)
    (steps : ∀ i r, hist.runs[i]? = some r → proxyFrom < n0 + i → n0 + i ≤ proxyTo →
      KeepsBook Q r) :
    ∀ j (inside : j < hist.runs.length), proxyFrom ≤ n0 + j → n0 + j ≤ proxyTo →
      Q (hist.runs[j].post.state.get usdc).storage := by
  refine through_ready hcov windows I U initial ?_
  intro i r found after upper k e S ready fork
  exact through_block ready fork listed reads (steps i r found after upper)

/-- No allowance at the end of the creation block, conditional on the grant
exclusions and storage separation for implementation frames. -/
theorem noAllowance_at_creation
    (cfg : hist.cfg = mainnetChainConfig)
    (windows : UsdcWindowPremises hist n0 mainnetCodeOf upgraderCode)
    (time : (hist.runs[proxyTo - n0]'windows.covers.2).block.header.timestamp ≤ 1737649007)
    (initial : UsdcSeedAt hist (proxyFrom - n0))
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0))
    (U : UpgraderWindowFacts hist n0 upgraderCode)
    (listed : UsdcListedApart usdcSeedPres)
    (sep : OnFrames hist n0 AllowanceApart) (denied : OnFrames hist n0 NoGrant) :
    NoAllowanceAt usdcBook hist (proxyTo - n0) := by
  have forks := mainnetForksInRange cfg windows.numbered windows.covers.2 time
  have I := mainnetAssemblyInputs initial forks apart
  have start := windows.covers.1
  have order : proxyFrom ≤ proxyTo := by decide
  intro inside
  refine through_windows (History.mainnet_forksSatisfy hist cfg) windows I U listed
    noAllowance_keys (fun h => (seed initial listed h).1) ?_ _ inside (by omega) (by omega)
  intro i r found lower upper
  have rootIn : ∀ root ∈ r.body.executions,
      RootsIn hist (proxyFrom + 1 - n0) (proxyTo - n0) root :=
    fun root hr => ⟨i, r, found, by omega, by omega, hr⟩
  exact keeps_noAllowance (fun root hr => denied root (rootIn root hr))
    (fun root hr => sep root (rootIn root hr))

end Blanc.V4.Usdc.Books
