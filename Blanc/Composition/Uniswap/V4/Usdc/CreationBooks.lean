import Blanc.Chain.HistoryFromBlock
import Blanc.Chain.NestedCallRecord
import Blanc.Composition.Uniswap.V4.Usdc.AllowanceOpenings
import Blanc.Composition.Uniswap.V4.Usdc.BalanceHistory

/-! # USDC books at the block that creates the manager

Both conclusions use the same seed state, signed openings and upgrade
history. The last block is included in the accounting interval. -/

namespace Blanc.V4.Usdc.Books

open Jaune Blanc.Chain Blanc.V4.Headline ProxyWindows PlacePoints WindowAssembly
  UpgraderCarry UpgraderJointAdmin UpgraderPhase AdminHistory AdminForks

variable {hist : History} {n0 : Nat}

/-- No call from a USDC context to the recovery precompile returned
the manager's address. Check each execution once, including failed paths. -/
def NoManagerRecovery (hist : History) (n0 : Nat) : Prop :=
  ∀ root, RootsIn hist (proxyFrom + 1 - n0) (proxyTo - n0) root →
    ¬ RecoveredTo (CallView.rootNode root) manager

theorem no_recovery_on_frames (sig : NoManagerRecovery hist n0) :
    OnFrames hist n0 (fun F => ¬ RecoveredTo F manager) := by
  intro root hr u hu _ _ _ _
  rintro ⟨c, hc, site, child, result, ne⟩
  obtain ⟨d, hd, ss, sc, sr⟩ := CallView.visit_call_record hu hc
  exact sig root hr ⟨d, hd, by rw [ss]; exact site, by rw [sc]; exact child,
    by rw [sr]; exact result, ne⟩


/-- The manager starts without allowances, and the supply covers all balances. -/
theorem usdcFromCreation_of_reads
    (cfg : hist.cfg = mainnetChainConfig)
    (windows : UsdcWindowReadings hist n0 mainnetCodeOf liftedUpgraderCode)
    (time : (hist.runs[proxyTo - n0]'windows.covers.2).block.header.timestamp ≤ 1737649007)
    (seed : UsdcSeedAt hist (proxyFrom - n0))
    (apart : UsdcHashedApart hist mainnetCodes (proxyFrom + 1 - n0) (proxyTo - n0))
    (noAdminCreation : NoCreationAtAdmin hist) (openings : OpeningCalls hist n0)
    (admin : CodeAtBlockEnd hist (proxyFrom - n0) usdcAdmin .empty)
    (listed : UsdcListedApart usdcSeedPres) (allowance : OnFrames hist n0 AllowanceApart)
    (balances : OnFrames hist n0 BalanceApart)
    (noCreate : NoEarlierCreation hist)
    (initial : CodeAtBlockEnd hist (proxyFrom - n0) manager .empty)
    (last : NonceAtBlockEnd hist (proxyTo - 1 - n0) manager 0)
    (sig : NoManagerRecovery hist n0)
    (creation : CreationTraffic hist n0) :
    UsdcFromCreation hist (proxyTo - n0) := by
  obtain ⟨-, W, U⟩ := windows_from_readings cfg windows time seed apart noAdminCreation openings admin
  have none := noAllowance_from_reads cfg W.toUsdcWindowPremises time seed apart U listed allowance
    noCreate initial last (no_recovery_on_frames sig) creation
  have bound := balances_at_creation cfg W.toUsdcWindowPremises time seed apart U listed balances
  exact headline windows.covers.2 (none windows.covers.2) bound

/-- The books and the manager's fork condition apply together to the suffix
starting at creation. The longer history also contains the legacy forks. -/
theorem on_manager_history {j : Nat} (inside : j < hist.runs.length)
    (cfg : hist.cfg = mainnetChainConfig)
    (time : mainnetCancunTimestamp ≤ hist.runs[j].block.header.timestamp)
    (books : UsdcFromCreation hist j) :
    UnderManagerForks (fromBlock hist j inside) ∧
      UsdcFromCreation (fromBlock hist j inside) 0 := by
  refine ⟨mainnet_underManagerForks _ cfg (fun r hr =>
    time.trans (fromBlock_time hist j inside r hr)), ?_⟩
  obtain ⟨first, eq⟩ := List.getElem?_eq_some_iff.mp (fromBlock_first hist j inside)
  have state : ((fromBlock hist j inside).runs[0]'first).post.state = hist.runs[j].post.state :=
    congrArg (fun r : Block.Run hist.cfg => r.post.state) eq
  refine ⟨?_, ?_⟩
  · intro h a
    exact Eq.mpr (congrArg (fun s => usdcBook.allowance (stateWorld s) manager a = 0) state)
      (books.1 inside a)
  intro h
  exact Eq.mpr (congrArg (fun s => BalancesWithin usdcToken (stateWorld s)
    (sload usdc (stateWorld s) 11)) state) (books.2 inside)

end Blanc.V4.Usdc.Books
