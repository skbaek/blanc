import Blanc.Chain.DelegateSpine
import Blanc.Chain.HistoryFrameSizes
import Blanc.Composition.Uniswap.V4.Usdc.ManagerGrant
import Blanc.Composition.Uniswap.V4.Usdc.AdminHistory

/-! # No grant from the manager before the block that creates it

The nonce at the last block before creation excludes any top-level send
during the codeless interval. A successful query to empty code cannot
produce an ERC-1271 approval. The creation block is treated separately. -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows PlacePoints AdminForks WindowAssembly

variable {hist : History} {n0 : Nat}

/-- No earlier creation tried to install code at the future manager address. -/
def NoEarlierCreation (hist : History) : Prop :=
  ∀ r ∈ hist.runs, proxyFrom < r.block.header.number → r.block.header.number < proxyTo →
    ∀ root ∈ r.body.executions, RootNoCreateAt manager root

private theorem notPrecompile {f : Fork} (scope : UsdcForkScope f) :
    ¬ f.ruleSet.isPrecompile manager := by
  simp only [UsdcForkScope, usdcForks, List.mem_cons, List.not_mem_nil, or_false] at scope
  rcases scope with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Observations for just the block containing deployment. Check the caller
at USDC entries and the code at manager validation entries, including
frames whose effects were rolled back. -/
def CreationTraffic (hist : History) (n0 : Nat) : Prop :=
  ∀ r, hist.runs[proxyTo - n0]? = some r → ∀ root ∈ r.body.executions,
    ∀ F ∈ root.run.frames,
      (F.start.context.recipient = usdc → F.start.context.caller ≠ manager) ∧
      (F.start.context.recipient = manager →
        calldataSelector F.start.context.calldata = selIsValidSignature →
        F.start.context.code.size = 0 ∨ F.start.context.code = managerCode)

/-- A continuation has its enclosing frame's call context. Its own
entry state supplies the bound on replies along the remaining spine. -/
private theorem query_of_entries (cfg : hist.cfg = mainnetChainConfig)
    (traffic : CreationTraffic hist n0)
    {r : Block.Run hist.cfg} (found : hist.runs[proxyTo - n0]? = some r)
    {root : TopLevel.Execution} (he : root ∈ r.body.executions)
    (n : Frame.Run.Node) (hn : n ∈ Frame.Run.rawNodes root.run) (entered : n.start.Entered)
    (recipient : n.start.context.recipient = manager)
    (selector : calldataSelector n.start.context.calldata = selIsValidSignature) :
    ManagerAtQuery n := by
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hn
  obtain ⟨u, hu, fresh, -, -, ctx⟩ := root_visit_on_spine (root_pc_zero root) hv
  have mem : u.node ∈ root.run.frames :=
    List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, fresh⟩, rfl⟩
  rw [ctx] at recipient selector
  rcases (traffic r found root he u.node mem).2 recipient selector with empty | deployed
  · left
    rw [ctx, empty]
  obtain ⟨-, noGas, cd, -⟩ := hist.root_frame_inputs (History.mainnet_forksSatisfy hist cfg)
    (List.mem_of_getElem? found) he mem
  have gas : v.node.start.context.block.rules.stateGas = none := by rw [ctx]; exact noGas
  right
  refine ⟨⟨?_, ?_, entered, gas⟩, ?_, frame_spine_reply_length_lt gas (entered_memoryPotential_lt entered)⟩
  · rw [ctx]
    exact beq_iff_eq.mpr recipient
  · rw [ctx, deployed]
  · rw [ctx]
    exact lt_trans cd (by decide)

theorem noGrant_from_reads
    (cfg : hist.cfg = mainnetChainConfig) (numbered : Numbered hist n0)
    (covers : n0 ≤ proxyFrom ∧ proxyTo - n0 < hist.runs.length)
    (time : (hist.runs[proxyTo - n0]'covers.2).block.header.timestamp ≤ 1737649007)
    (noCreate : NoEarlierCreation hist)
    (initial : CodeAtBlockEnd hist (proxyFrom - n0) manager .empty)
    (last : NonceAtBlockEnd hist (proxyTo - 1 - n0) manager 0)
    (sig : OnFrames hist n0 (fun F => ¬ RecoveredTo F manager))
    (creation : CreationTraffic hist n0) :
    OnFrames hist n0 NoGrant := by
  have base := covers.1
  have forks := mainnet_underUsdcForks cfg numbered covers (by
    intro r found
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp found
    exact Nat.lt_of_le_of_lt time (by decide))
  obtain ⟨start, code⟩ := initial
  obtain ⟨stop, nonce⟩ := last
  have lt : proxyFrom < proxyTo := by decide
  have seedBare : Bare manager 0 hist.runs[proxyFrom - n0].post.state := by
    refine ⟨?_, Nat.zero_le _⟩
    change (hist.runs[proxyFrom - n0].post.state.getCode manager).size = 0
    rw [code]
    rfl
  have scope (i : Nat) (hi : i < hist.runs.length)
      (lo : proxyFrom - n0 < i) (up : i ≤ proxyTo - 1 - n0) :
      UsdcForkScope hist.runs[i].fork :=
    forks _ (List.getElem_mem hi) (by rw [numbered i hi]; omega) (by rw [numbered i hi]; omega)
  have span := history_bare (show proxyFrom - n0 ≤ proxyTo - 1 - n0 by omega) stop
    (show systemAddress ≠ manager by decide) (fun i hi lo up => by
      have covered := scope i hi lo up
      have rules := usdcForkScope_admin_rules covered
      exact ⟨rules.1, rules.2.1, notPrecompile covered⟩)
    (fun i hi lo up => noCreate _ (List.getElem_mem hi)
      (by rw [numbered i hi]; omega) (by rw [numbered i hi]; omega)) seedBare
  have zero := (span _ stop (by omega) le_rfl).1.2
  rw [nonce, Nat.zero_add] at zero
  intro root hr u hu fresh recp v frame
  have excluded := sig root hr u hu fresh recp v frame
  obtain ⟨i, r, found, lo, up, he⟩ := hr
  by_cases endBlock : i = proxyTo - n0
  · subst i
    have mem : u.node ∈ root.run.frames :=
      List.mem_map.mpr ⟨u, List.mem_filter.mpr ⟨hu, fresh⟩, rfl⟩
    have inside : PlaceCarry.VisitIn (CallView.rootNode root) u.node := ⟨u, hu, fresh, rfl⟩
    refine ⟨(creation r found root he u.node mem).1 recp, excluded,
      not_approved inside frame.entered ?_ (query_of_entries cfg creation found he)⟩
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp found
    have block := execution_block he (History.mainnet_forksSatisfy hist cfg _ (List.get_mem _ _))
    rw [Frame.Run.visits_block root.run hu, block]
    exact forks _ (List.getElem_mem hi) (by rw [numbered _ hi]; omega) (by rw [numbered _ hi]; omega)
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp found
  obtain ⟨block, empty⟩ := (span i hi (by omega) (by omega)).2 (by omega) root he
  refine noGrant_before hu fresh frame.entered ?_ empty ?_ excluded
  · rw [block]
    exact scope i hi (by omega) (by omega)
  intro sender
  have atMost := Finset.single_le_sum (f := blockSentCount hist manager)
    (fun j _ => Nat.zero_le _) (show i ∈ Finset.Ioc (proxyFrom - n0) (proxyTo - 1 - n0) from
      Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
  have small := atMost.trans zero
  rw [blockSentCount, List.getElem?_eq_getElem hi] at small
  exact Nat.not_lt_of_ge small (sentCount_pos_of_mem he sender)

/-- Zero allowance for every spender at the end of the manager's creation
block. The manager's callers and validation code in that block
are described by `CreationTraffic`. -/
theorem noAllowance_from_reads {upgraderCode : UsdcWindow → ByteArray}
    (cfg : hist.cfg = mainnetChainConfig)
    (windows : UsdcWindowPremises hist n0 mainnetCodeOf upgraderCode)
    (time : (hist.runs[proxyTo - n0]'windows.covers.2).block.header.timestamp ≤ 1737649007)
    (seed : UsdcSeedAt hist (proxyFrom - n0))
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0))
    (U : UpgraderWindowFacts hist n0 upgraderCode)
    (listed : UsdcListedApart usdcSeedPres) (sep : OnFrames hist n0 AllowanceApart)
    (noCreate : NoEarlierCreation hist)
    (initial : CodeAtBlockEnd hist (proxyFrom - n0) manager .empty)
    (last : NonceAtBlockEnd hist (proxyTo - 1 - n0) manager 0)
    (sig : OnFrames hist n0 (fun F => ¬ RecoveredTo F manager))
    (creation : CreationTraffic hist n0) :
    NoAllowanceAt usdcBook hist (proxyTo - n0) :=
  noAllowance_at_creation cfg windows time seed apart U listed sep
    (noGrant_from_reads cfg windows.numbered windows.covers time noCreate initial last sig creation)

end Blanc.V4.Usdc.Books
