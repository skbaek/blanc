import Blanc.Chain.StorageCarryQuiet
import Blanc.Uniswap.V4.Usdc.V2GrantFrame
import Blanc.Uniswap.V4.Usdc.MainnetStores

/-! # USDC's quiet frames: the rescue handlers and the linked library

Goal `blanc-uniswap-line-v1`, the USDC history (WSL's request of 2026-12-12). The implementation
side's frame facts (A) and (B) leave one case open: the rescue handler (selector `0xb2118a8d`),
which stores nothing on its own spine but makes calls, so its effect on USDC's storage is its
children's. The history side takes such a frame as a `QuietFrame` and descends into it
(`Chain.quiet_frame_carry`, `Chain.history_storage_carry_of_quiet_members`).

* `quiet_of_storeFree`: a frame running an implementation in USDC's storage whose spine stores
  nothing is quiet (no `SELFDESTRUCT` by (D), no state gas under USDC's forks).
* `quiet_of_library`: a frame running the linked library is quiet ((L)).
* `mainnetLedger_quiet`, `mainnetAllowance_quiet`: WSL's `mainnetLedger` and
  `mainnetAllowanceCases` with the rescue alternative as a quiet frame.
-/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.V4.Headline

/-- USDC's forks have no state gas. -/
theorem usdcScope_noStateGas {fork : Fork} (scope : UsdcForkScope fork) :
    (Fork.ruleSet fork).stateGas = none := by
  simp only [UsdcForkScope, usdcForks, List.mem_cons, List.not_mem_nil, or_false] at scope
  rcases scope with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> rfl

/-- **A store-free implementation frame is quiet.** -/
theorem quiet_of_storeFree {v : UsdcVersion} {fork : Fork} {F : Frame.Run.Node}
    (scope : UsdcForkScope fork) (frame : UsdcRuns mainnetCodes v fork F)
    (free : Blanc.Lift.SpineSStoreP F (fun _ => False)) : QuietFrame F where
  noStore := free
  noDelete := fun m hm =>
    (mainnetDelegatesOnly v fork F scope frame.fork frame.code frame.entered m hm).1
  noStateGas := by
    change (Fork.ruleSet F.start.context.block.fork).stateGas = none
    rw [frame.fork]
    exact usdcScope_noStateGas scope

/-- **A frame running the linked library is quiet**, in any storage context. -/
theorem quiet_of_library {fork : Fork} {F : Frame.Run.Node} (scope : UsdcForkScope fork)
    (hfork : F.start.context.block.fork = fork) (code : F.start.context.code = mainnetCodes.lib)
    (entered : F.start.Entered) : QuietFrame F where
  noStore := fun m hm st => (libraryPersists fork F scope hfork code entered m hm).2.2 st
  noDelete := fun m hm => (libraryPersists fork F scope hfork code entered m hm).1
  noStateGas := by
    change (Fork.ruleSet F.start.context.block.fork).stateGas = none
    rw [hfork]
    exact usdcScope_noStateGas scope

/-- **(B) with the rescue case quiet**: a committed implementation frame is quiet or keeps the
balances covered. -/
theorem mainnetLedger_quiet {v : UsdcVersion} {fork : Fork} {F : Frame.Run.Node} {w : World}
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes v fork F)
    (formed : UsdcFrameWellFormed F.start.state.world) (exit : exitWorld? F.exit = some w) :
    QuietFrame F ∨ Migration.Coverage v F w :=
  (mainnetLedger scope frame formed exit).imp_left fun h =>
    quiet_of_storeFree scope frame.toUsdcRuns h.2

/-- **(A) with the rescue case quiet**: an allowance from `a` that appears in a committed
implementation frame appears in a quiet frame, or by `a`'s act, or in a V2.2 signed grant whose
owner is `a`. -/
theorem mainnetAllowance_quiet {F : Frame.Run.Node} {fork : Fork} {v : UsdcVersion}
    {a b : Address} {w : World} (scope : UsdcForkScope fork)
    (frame : UsdcFrame mainnetCodes v fork F) (formed : UsdcFrameWellFormed F.start.state.world)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (zero : usdcBook.allowance F.start.state.world a b = 0)
    (exit : exitWorld? F.exit = some w) (pos : usdcBook.allowance w a b ≠ 0) :
    QuietFrame F ∨
      (a = F.start.context.caller ∨ RecoveredTo F a ∨ Approved1271 F a) ∨
      (v = .v22 ∧ word F.start.context.calldata ∈ Authorization.selectors .v22 .grant ∧
        a = Authorization.Grant.owner F) :=
  (mainnetAllowanceCases scope frame formed apart zero exit pos).imp_left fun h =>
    quiet_of_storeFree scope frame.toUsdcRuns h.2

end Blanc.V4.Usdc
