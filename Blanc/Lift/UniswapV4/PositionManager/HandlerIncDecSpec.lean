import Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecDeltas

/-! # The increase and decrease handlers as plug-ins for the action loop

Row B2f of goal `blanc-uniswap-line-v1`, family (C). `decreaseWalk` and `increaseWalk`
(`HandlerIncDec`) in the shape the action loop (`HandlerEntry`, branch `claude/v4-b2f-actions`)
plugs handlers into: action `0x00` (`INCREASE_LIQUIDITY`) runs `t_4b63_c262` and `0x01`
(`DECREASE_LIQUIDITY`) runs `t_4a0e_c265`, each on six arguments, and `0x04`
(`INCREASE_LIQUIDITY_FROM_DELTAS`, `deltasWalk`) runs `t_4a79_c264` on five; the last argument
is the hook data's length. Their liquidity premise names the token, so the plug-ins ask for it at every token.

`BodySpec` and `HandlerSpec` are copies of `HandlerEntry`'s, kept here under the same names until
that branch lands; on landing, delete them and open `HandlerEntry` instead.
-/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerIncDecSpec

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerIncDec HandlerIncDecDeltas

/-- Copy of `HandlerEntry.BodySpec`: a body run on `n` arguments meeting `pre`, entered with
`FmpOk`, returns to `rest` with `FmpOk`, and meets the store and spawn obligations. -/
def BodySpec (F : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (body : SFunc) (n : Nat) (pre : List U256 → Prop) : Prop :=
  ∀ (nd : Frame.Run.Node) (ek : Option Frame.Run.Node) (M : Memory) (args : List U256) (ret : U256)
    (rest : List U256), args.length = n → pre args → FmpOk M →
    SFunc.RunPrefix cert nd body ek → nd.start.context = F.start.context →
    nd.start.state.stack = args ++ ret :: rest → nd.start.state.memory.ByteEq M →
    (∀ mid (M' : Memory), ek = some mid → mid.start.context = F.start.context →
      mid.start.state.stack = rest → mid.start.state.memory.ByteEq M' → FmpOk M' →
      Ahead F S C mid none) →
    Ahead F S C nd ek

/-- Copy of `HandlerEntry.HandlerSpec`: the last argument, the hook data's length, is below
`2 ^ 64`. -/
def HandlerSpec (F : Frame.Run.Node) (S : Frame.Run.Node → Prop) (C : Frame.Run.Node → Spawn → Prop)
    (body : SFunc) (n : Nat) : Prop :=
  BodySpec F S C body n fun args => (args.getLastD 0).toNat < 2 ^ 64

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
