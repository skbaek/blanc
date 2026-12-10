import Blanc.Lift.UniswapV4.PositionManager.HandlerEntry
import Blanc.Lift.UniswapV4.PositionManager.HandlerBurnNotify

/-! # The burn handler as a plug-in for the action loop

Row B2f of goal `blanc-uniswap-line-v1`: `burnWalk` (`HandlerBurnNotify`) discharges the burn field
of `HandlerEntry.ActionSpecs`. Its liquidity premise names the burned token, so the plug-in asks for
it at every token: a `modifyLiquidity` call whose salt is a token the guard checked is allowed. -/

namespace Blanc.Lift.UniswapV4.PositionManager.HandlerEntryBurn

open Jaune Blanc.Lift Blanc.Chain
open ApprovalWalk SubscribeWalk HandlerKit HandlerFmp HandlerBurn HandlerBurnCall HandlerBurnNotify
open HandlerEntry

variable {F : Frame.Run.Node} {S : Frame.Run.Node → Prop} {C : Frame.Run.Node → Spawn → Prop}

/-- **Burn's handler spec**: under `burnWalk`'s premises, at every token, the burn handler
(`272`, `0x41c1`) meets `HandlerSpec`, the interface the action loop plugs handlers into. -/
theorem burnSpec (rules : F.start.context.block.rules.stateGas = none)
    (hS : ∀ x, BurnStore F x → S x) (hSub : ∀ x, BurnSubStore F x → S x)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s)
    (hLiq : ∀ (x0 : U256) g x s, GuardAt F g x0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      C x s) :
    HandlerSpec F S C t_41c1_c272 5 := by
  intro nd ek M args ret rest len pre fmp hs hc hst hm k
  match args, len, pre, hst with
  | [x0, x1, x2, x3, x4], _, pre, hst =>
    exact burnWalk rules hS hSub hC (hLiq x0) hNotify fmp pre hs hc hst hm rfl k


/-- **Burn-only requests**: under `burnSpec`'s premises, the action specs for requests whose every
action is a burn (code `0x03`); the other codes are excluded by `ActOk`, so their fields are
vacuous. -/
theorem burnOnlySpecs (rules : F.start.context.block.rules.stateGas = none)
    (hS : ∀ x, BurnStore F x → S x) (hSub : ∀ x, BurnSubStore F x → S x)
    (hC : ∀ x s, s.child.message.context.isStatic = true → C x s)
    (hLiq : ∀ (x0 : U256) g x s, GuardAt F g x0 →
      Frame.Run.spine g.run <:+ Frame.Run.spine F.run →
      StaticPrefix g x → nodeSpawn x = some s →
      calldataSelector s.child.message.context.calldata = V4.selModifyLiquidity →
      calldataWord s.child.message.context.calldata 8 = x0.toNat → C x s)
    (hNotify : ∀ x s, nodeSpawn x = some s → s.child.message.context.calldata.headD 0 = 0xb1 →
      C x s) :
    ActionSpecs F S C (· = 0x03) where
  increase h := absurd h (by decide)
  decrease h := absurd h (by decide)
  mint h := absurd h (by decide)
  burn _ := burnSpec rules hS hSub hC hLiq hNotify
  increaseDeltas h := absurd h (by decide)
  mintDeltas h := absurd h (by decide)
  settle h := absurd h (by decide)
  settlePair h := absurd h (by decide)
  take h := absurd h (by decide)
  takePair h := absurd h (by decide)
  closeCurrency h := absurd h (by decide)
  clearOrTake h := absurd h (by decide)
  sweep h := absurd h (by decide)
  wrap h := absurd h (by decide)
  unwrap h := absurd h (by decide)

end Blanc.Lift.UniswapV4.PositionManager.HandlerEntryBurn
