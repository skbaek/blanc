import Blanc.Lift.UniswapV4.PositionManager.HandlerEntryBurn
import Blanc.Lift.UniswapV4.PositionManager.ActionBodies

/-! # Burns and the non-handler actions as plug-ins for the action loop

Row B2f of goal `blanc-uniswap-line-v1`: the burn handler (`HandlerEntryBurn.burnSpec`) and the nine
non-handler action bodies (`ActionBodies`) discharge the fields of `HandlerEntry.ActionSpecs` for
codes `0x03` and `nonHandlerCodes`. The bodies add one premise to burn's: `SendsSafe C`, every spawn
(static or not) whose data is empty or begins with neither `0x5a` (`modifyLiquidity`) nor `0x48`
(`unlock`) meets `C`.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerEntryActions

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall HandlerBurnNotify
open HandlerEntry HandlerEntryBurn ActionKit ActionBodies

/-- The codes of the actions that run no liquidity handler: settle (`0x0b`), settle a pair
(`0x0d`), take (`0x0e`), take a pair (`0x11`), close a currency (`0x12`), clear or take (`0x13`),
sweep (`0x14`), wrap (`0x15`), unwrap (`0x16`). -/
def nonHandlerCodes : List U256 := [0x0b, 0x0d, 0x0e, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16]

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **Requests of burns and non-handler actions**: under `burnSpec`'s premises and `SendsSafe C`,
the action specs for requests whose every action is a burn (`0x03`) or in `nonHandlerCodes`; the
other handlers' codes are excluded by `ActOk`, so their fields are vacuous. Widens
`HandlerEntryBurn.burnOnlySpecs`. -/
theorem burnAndPlainSpecs (rules : F.start.context.block.rules.stateGas = none)
    (hS : ∀ x, BurnStore F x → S x) (hSub : ∀ x, BurnSubStore F x → S x)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s)
    (hLiq : ∀ (x0 : U256) g x s, GuardAt F g x0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      C x s)
    (safe : SendsSafe C) :
    ActionSpecs F S C (fun a => a = 0x03 ∨ a ∈ nonHandlerCodes) where
  increase h := absurd h (by decide)
  decrease h := absurd h (by decide)
  mint h := absurd h (by decide)
  burn _ := burnSpec rules hS hSub hC hLiq hNotify
  increaseDeltas h := absurd h (by decide)
  mintDeltas h := absurd h (by decide)
  settle _ := body0b rules safe
  settlePair _ := body0d rules safe
  take _ := body0e rules safe
  takePair _ := body11 rules safe
  closeCurrency _ := body12 rules safe
  clearOrTake _ := body13 rules safe
  sweep _ := body14 rules safe
  wrap _ := body15 rules safe
  unwrap _ := body16 rules safe

/-- **Requests of non-handler actions only**: under `SendsSafe C` alone, at any `S`, the action
specs for requests whose every action is in `nonHandlerCodes`. -/
theorem plainSpecs (rules : F.start.context.block.rules.stateGas = none) (safe : SendsSafe C) :
    ActionSpecs F S C (· ∈ nonHandlerCodes) where
  increase h := absurd h (by decide)
  decrease h := absurd h (by decide)
  mint h := absurd h (by decide)
  burn h := absurd h (by decide)
  increaseDeltas h := absurd h (by decide)
  mintDeltas h := absurd h (by decide)
  settle _ := body0b rules safe
  settlePair _ := body0d rules safe
  take _ := body0e rules safe
  takePair _ := body11 rules safe
  closeCurrency _ := body12 rules safe
  clearOrTake _ := body13 rules safe
  sweep _ := body14 rules safe
  wrap _ := body15 rules safe
  unwrap _ := body16 rules safe

end Blanc.Lift.UniswapV4.PositionManager.HandlerEntryActions
