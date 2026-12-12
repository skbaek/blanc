import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferSafe
import Blanc.Composition.Lift.UniswapV4.PositionManager.TransferSafeData

/-! # The three deployed transfer entries, from the frame's first instruction

Every step of a frame of the deployed position manager that dispatches to a transfer entry meets
the transfer walk's per-step obligations: each `SSTORE` is a balance write or a write to a word of
the token after the transfer check, and each call sends a selector the transfers send and is
static or followed by no store. -/

namespace Blanc.Lift.UniswapV4.PositionManager.TransferWalk

open Jaune Blanc.Lift Blanc.Chain

/-- **The transfer entries, step by step.** -/
theorem transfer_frame (e : TransferEntry) {F : Frame.Run.Node} {mem : Memory}
    (rules : F.start.context.block.rules.stateGas = none)
    (selector : Bytes.toU256 (F.start.context.calldata.sliceD 0 32 0) >>>
      (Bytes.toU256 [0xe0]).toNat = e.selector)
    (hs : SFunc.RunPrefix cert F t_0000_c0 none) (hst : F.start.state.stack = [])
    (hm : F.start.state.memory.ByteEq mem) :
    ∀ x ∈ Frame.Run.spine F.run,
      (IsSStoreNode x → TransferStore F x) ∧ ∀ s, nodeSpawn x = some s → TransferCall x s := by
  intro x hx
  have walk : Goal F F x F none := by
    apply dispatch e selector hs rfl hst hm rfl
    intro nx hs hc hst hm hw
    cases e with
    | transferFrom => exact transferFrom_body rules hs hc hst hm hw
    | safeTransferFrom => exact safeTransferFrom_body rules hs hc hst hm hw
    | safeTransferFromData => exact safeTransferFromData_body rules hs hc hst hm hw
  exact walk (spine_self_mem F) List.suffix_rfl hx

end Blanc.Lift.UniswapV4.PositionManager.TransferWalk
