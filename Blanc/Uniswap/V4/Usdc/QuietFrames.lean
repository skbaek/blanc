import Blanc.Chain.StorageCarryQuiet
import Blanc.Uniswap.V4.Usdc.V22PermitFrame
import Blanc.Uniswap.V4.Usdc.MainnetStores

/-! # Nested calls from USDC rescue handlers and the linked library

The rescue handlers leave storage changes to their children. The frame
condition in `StorageCarryQuiet` lets the history proof descend into
those calls. Both permit formats already identify the signing owner. -/

namespace Blanc.V4.Usdc

open Jaune Blanc.Chain Blanc.V4.Headline

/-- USDC's forks have no state gas. -/
theorem usdcScope_noStateGas {fork : Fork} (scope : UsdcForkScope fork) :
    (Fork.ruleSet fork).stateGas = none := by
  simp only [UsdcForkScope, usdcForks, List.mem_cons, List.not_mem_nil, or_false] at scope
  rcases scope with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A store-free implementation frame is quiet. -/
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

/-- A frame running the linked library is quiet, in any storage context. -/
theorem quiet_of_library {fork : Fork} {F : Frame.Run.Node} (scope : UsdcForkScope fork)
    (hfork : F.start.context.block.fork = fork) (code : F.start.context.code = mainnetCodes.lib)
    (entered : F.start.Entered) : QuietFrame F where
  noStore := fun m hm st => (libraryPersists fork F scope hfork code entered m hm).2.2 st
  noDelete := fun m hm => (libraryPersists fork F scope hfork code entered m hm).1
  noStateGas := by
    change (Fork.ruleSet F.start.context.block.fork).stateGas = none
    rw [hfork]
    exact usdcScope_noStateGas scope

/-- A committed implementation frame is quiet or preserves balance coverage. -/
theorem mainnetLedger_quiet {v : UsdcVersion} {fork : Fork} {F : Frame.Run.Node} {w : World}
    (scope : UsdcForkScope fork) (frame : UsdcFrame mainnetCodes v fork F)
    (formed : UsdcFrameWellFormed F.start.state.world) (exit : exitWorld? F.exit = some w) :
    QuietFrame F ∨ Migration.Coverage v F w :=
  (mainnetLedger scope frame formed exit).imp_left fun h =>
    quiet_of_storeFree scope frame.toUsdcRuns h.2

/-- An allowance appearing outside a quiet frame requires the owner's act. -/
theorem mainnetAllowance_quiet {F : Frame.Run.Node} {fork : Fork} {v : UsdcVersion}
    {a b : Address} {w : World} (scope : UsdcForkScope fork)
    (frame : UsdcFrame mainnetCodes v fork F) (formed : UsdcFrameWellFormed F.start.state.world)
    (apart : UsdcFrameApart F [(mapPre (addrWord a) 10, 0), (usdcAllowancePre a b, 0)])
    (zero : usdcBook.allowance F.start.state.world a b = 0)
    (exit : exitWorld? F.exit = some w) (pos : usdcBook.allowance w a b ≠ 0) :
    QuietFrame F ∨ (a = F.start.context.caller ∨ RecoveredTo F a ∨ Approved1271 F a) :=
  (mainnetAllowanceOrRescue scope frame formed apart zero exit pos).imp_left fun h =>
    quiet_of_storeFree scope frame.toUsdcRuns h.2

end Blanc.V4.Usdc
