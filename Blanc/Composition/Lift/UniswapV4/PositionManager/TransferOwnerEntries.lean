import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferOwnerSafe
import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferOwnerSafeData

/-! # The three deployed transfer entries store only a nonzero owner

As `transfer_frame` (`TransferEntries`), with the owner-valued walk (`TransferOwnerKit`): every
`SSTORE` of a frame of the deployed position manager that dispatches to a transfer entry meets
`TransferStoreNZ`, so its store to the owner word (base `2`) writes a nonzero word. -/

namespace Blanc.Lift.UniswapV4.PositionManager.TransferWalk

open Jaune Blanc.Lift Blanc.Chain

/-- **The transfer entries, step by step, owner value named.** -/
theorem transfer_frameOwner (e : TransferEntry) {F : Frame.Run.Node} {mem : Memory}
    (rules : F.start.context.block.rules.stateGas = none)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = e.selector)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hst : F.start.state.stack = [])
    (hm : F.start.state.memory.ByteEq mem) :
    ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TransferStoreNZ F x) ∧ ∀ s, nodeSpawn x = some s → TransferCall x s := by
  intro x hx
  have walk : Owner.Goal F F x F none := by
    apply dispatchAt e selector hs rfl hst hm rfl
    intro nx hs hc hst hm hw
    cases e with
    | transferFrom => exact Owner.transferFrom_body rules hs hc hst hm hw
    | safeTransferFrom => exact Owner.safeTransferFrom_body rules hs hc hst hm hw
    | safeTransferFromData => exact Owner.safeTransferFromData_body rules hs hc hst hm hw
  exact walk (spine_self_mem F) List.suffix_rfl hx

end Blanc.Lift.UniswapV4.PositionManager.TransferWalk
