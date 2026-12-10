import Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas
import Blanc.Lift.UniswapV4.PositionManager.HandlerEntry

/-! # The increase and decrease handlers as plug-ins for the action loop

Row B2f of goal `blanc-uniswap-line-v1`, family (C). `decreaseWalk` and `increaseWalk`
(`HandlerIncDec`) in the shape the action loop (`HandlerEntry`) plugs handlers into: action `0x00`
(`INCREASE_LIQUIDITY`) runs `t_4b63_c262` and `0x01` (`DECREASE_LIQUIDITY`) runs `t_4a0e_c265`, each on six arguments, and `0x04`
(`INCREASE_LIQUIDITY_FROM_DELTAS`, `deltasWalk`) runs `t_4a79_c264` on five; the last argument
is the hook data's length. Their liquidity premise names the token, so the plug-ins ask for it at every token.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerIncDec HandlerIncDecDeltas
open HandlerEntry

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **Decrease's handler spec**: at every token, the decrease handler (`265`, `0x4a0e`) meets
`HandlerSpec`; it stores nothing, so the store obligation `S` is free. -/
theorem decreaseSpec (rules : F.start.context.block.rules.stateGas = none)
    (hLiq : ∀ (x0 : U256) g x s, GuardAt F g x0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    HandlerSpec F S C t_4a0e_c265 6 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact decreaseWalk rules (hLiq x0) hNotify fmp pre hs hc hst hm rfl k

/-- **Increase's handler spec**: at every token, the increase handler (`262`, `0x4b63`) meets
`HandlerSpec`; it stores nothing, so the store obligation `S` is free. -/
theorem increaseSpec (rules : F.start.context.block.rules.stateGas = none)
    (hLiq : ∀ (x0 : U256) g x s, GuardAt F g x0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    HandlerSpec F S C t_4b63_c262 6 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4, x5], _, pre, hst =>
    exact increaseWalk rules (hLiq x0) hNotify fmp pre hs hc hst hm rfl k

/-- **Increase-from-deltas' handler spec**: at every token, the handler (`264`, `0x4a79`) meets
`HandlerSpec`; it stores nothing, and its manager reads are static calls. -/
theorem deltasSpec (rules : F.start.context.block.rules.stateGas = none)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s)
    (hLiq : ∀ (x0 : U256) g x s, GuardAt F g x0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xd8 →
      C x s) :
    HandlerSpec F S C t_4a79_c264 5 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4], _, pre, hst =>
    exact deltasWalk rules hC (hLiq x0) hNotify fmp pre hs hc hst hm rfl k

end Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec
