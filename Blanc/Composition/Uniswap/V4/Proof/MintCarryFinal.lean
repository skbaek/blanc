import Blanc.Composition.Uniswap.V4.Proof.MintCarryAssembly
import Blanc.Composition.Uniswap.V4.Proof.MintCarryCallRecord
import Blanc.Composition.Uniswap.V4.Proof.MintCarryBurnOrder

/-!
# The mint carry with WSL's walks plugged in

Goal `blanc-uniswap-line-v1`, brief `v4-mac-burnorder-20261212`. `MintCarryWalks` with its
`filingOrder` and `callRecord` fields discharged by WSL's proofs (`filingOrder`,
`MintCarryFilingOrder`; `callRecord`, `MintCarryCallRecord`) and its `burnStoreOrder` field by
`burnStoreOrder_of` (`MintCarryBurnOrder`, brief `v4-mac-burnwalk-20261212`): `mintCarryWalks`
and `unmintedEmptyFrom` take no hypothesis.
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline

/-- **The named walks from the burn store order alone.** -/
theorem mintCarryWalks_of_burnStoreOrder
    (order : ∀ {F : Frame.Run.Node},
      (entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry) →
      PosmFrame F → AllStaticProtectedKept F → FrameSized F →
      (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
      (∀ g ∈ Frame.Run.spine F.run, g.start.state.world.state.getCode manager = managerCode) →
      ¬ F.start.context.block.rules.isPrecompile manager → ∀ t : U256, BurnStoreOrder F t) :
    MintCarryWalks where
  burnStoreOrder := order
  filingOrder := filingOrder
  callRecord := callRecord

/-- **`UnmintedEmptyFrom` from the burn store order alone.** -/
theorem unmintedEmptyFrom_of_burnStoreOrder
    (order : ∀ {F : Frame.Run.Node},
      (entrySelector F = selModifyLiquiditiesWithoutUnlock ∨ entrySelector F = selCallbackEntry) →
      PosmFrame F → AllStaticProtectedKept F → FrameSized F →
      (F.start.state.world.state.get Posm.addr).code.size ≠ 0 →
      (∀ g ∈ Frame.Run.spine F.run, g.start.state.world.state.getCode manager = managerCode) →
      ¬ F.start.context.block.rules.isPrecompile manager → ∀ t : U256, BurnStoreOrder F t) :
    UnmintedEmptyFrom :=
  unmintedEmptyFrom_of_walks (mintCarryWalks_of_burnStoreOrder order)

/-- **The named walks**, all proved. -/
theorem mintCarryWalks : MintCarryWalks :=
  mintCarryWalks_of_burnStoreOrder burnStoreOrder_of

/-- **`UnmintedEmptyFrom`**, from the proved walks. -/
theorem unmintedEmptyFrom : UnmintedEmptyFrom :=
  unmintedEmptyFrom_of_walks mintCarryWalks

end Blanc.V4.Proof
