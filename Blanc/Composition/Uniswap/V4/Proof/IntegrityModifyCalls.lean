import Blanc.Composition.Lift.UniswapV4.PositionManager.ModifyCallHead
import Blanc.Composition.Uniswap.V4.Proof.IntegrityHandlerRules

/-!
# Row B2f: `modifyLiquidities` sends no `modifyLiquidity`

Goal `blanc-uniswap-line-v1`, D14, row B2f. `IntegrityHandlerRules` states the request entries'
frame rules under two named hypotheses; this module discharges `ModifyCallsApart`:

* `modifyCallsApart`: in a frame entered by `modifyLiquidities`, every spawn's call data begins
  with `0x48` (`ModifyCallHead.modifyFrame`: the selector word of `unlock`, `0x48c89491`, stored at
  the free-memory pointer and read by the `CALL` at `0x21ba`), so its selector is not
  `modifyLiquidity`'s (`0x5a6bcfda`). The recipient premise is not needed.
* `rowB2ef_handlerRules`, `rowB2ef_frameRules`: rows B2e/B2f with no premise (the handlers'
  static spawns are `handlerStaticSpawnsSafe`).
-/

namespace Blanc.V4.Proof

open Jaune Blanc.Chain Blanc.V4 Blanc.V4.Headline Blanc.Lift
open Blanc.Lift.UniswapV4.PositionManager (cert cert_check t_0000_c0)

/-- **Every spawn of a `modifyLiquidities` frame** sends `unlockWindow` of the frame's call data,
and no node after it spawns: the frame makes one call. -/
theorem modify_spawn_last {F : Frame.Run.Node} (e : entrySelector F = selModifyLiquidities)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ c ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn c = some s →
      Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.UnlockSends F c s ∧
        Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.TailNoSpawn c := by
  intro c hc s spawn
  obtain ⟨tree, found, spine⟩ := lift_prefix_node cert_check frame.code frame.entered.pc
  cases Option.some.inj (found.symm.trans (show cert.prog[0]? = some t_0000_c0 from rfl))
  have memory : F.start.state.memory.ByteEq Memory.empty :=
    frame.entered.memory ▸ Memory.ByteEq.refl _
  rw [show selModifyLiquidities = 0xdd46508f by decide +kernel] at e
  have word := Blanc.Lift.UniswapV4.PoolManager.calldataWord_shr_of_selector e (by decide)
  rw [show (0xdd46508f : Nat).toU256 =
    Blanc.Lift.UniswapV4.PositionManager.ShellLock.Shell.selector .modify by decide +kernel] at word
  have long := Blanc.Lift.UniswapV4.PositionManager.ShellLock.four_le_length
    (S := [0xdd, 0x46, 0x50, 0x8f]) rfl (by decide) (e.trans (by decide +kernel))
  have ahead := Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.modifyFrameOnce (S := fun _ => True)
    frame.noStateGas word long sized.1 spine rfl frame.entered.stack memory rfl List.suffix_rfl
  exact (ahead c hc).2 s spawn

/-- **Every spawn of a `modifyLiquidities` frame**, to any recipient, carries call data whose first
byte is `unlock`'s `0x48`. -/
theorem modify_spawn_head {F : Frame.Run.Node} (e : entrySelector F = selModifyLiquidities)
    (frame : PosmFrame F) (sized : FrameSized F) :
    ∀ c ∈ Frame.Run.spine F.run, ∀ s, nodeSpawn c = some s →
      s.child.message.context.calldata.headD 0 = 0x48 := fun c hc s spawn =>
  Blanc.Lift.UniswapV4.PositionManager.ModifyCallHead.unlockHead_of_sends
    (modify_spawn_last e frame sized c hc s spawn).1

/-- **`modifyLiquidities` sends no `modifyLiquidity`**: every spawn of its frame, to any
recipient, carries call data whose first byte is `unlock`'s `0x48`. -/
theorem modifyCallsApart : ModifyCallsApart := by
  intro F e frame _ sized c s hc spawn _
  have head := modify_spawn_head e frame sized c hc s spawn
  rw [show selModifyLiquidity = (Bytes.toU256 [0x5a, 0x6b, 0xcf, 0xda]).toNat by decide +kernel]
  exact calldataSelector_ne_of_head rfl (by rw [head]; decide)

/-- **Row B2f's part of the request entries' frame rules**, with no premise. -/
theorem rowB2ef_handlerRules : PosmHandlerRulesOn (· ∈ rowB2ef) :=
  posmHandlerRules_rowB2ef modifyCallsApart

/-- **The request entries' frame rules** (rows B2e and B2f), with no premise. -/
theorem rowB2ef_frameRules : PosmFrameRulesOn (· ∈ rowB2ef) :=
  posmFrameRules_rowB2ef modifyCallsApart

end Blanc.V4.Proof
