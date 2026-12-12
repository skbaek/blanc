import Blanc.Chain.PlaceCarry
import Blanc.Uniswap.V4.Usdc.TraceConduct
import Blanc.Lift.UniswapV4.PoolManager.LayoutBridgeSlices
import Blanc.Lift.UniswapV4.PositionManager.DelegateSite

/-! # From the role holders' calldata to the implementation restrictions

Forwarding preserves sender and calldata. Equality of the proxy's storage
at entry suffices for identifying the current roles and supply.
-/

namespace Blanc.V4.Usdc.Trace.Usable

open Jaune Blanc.Chain Blanc.Chain.CallView Blanc.Lift Blanc.Lift.BinaryDispatch
open Blanc.V4.Headline Blanc.Lift.UniswapV4
open PositionManager.DelegateSite (calldataSelector_of_word)

theorem Allowed.of_call {F : Frame.Run.Node} {r : Address} {items inside : List Item}
    {made : Call} {after : World}
    (conduct : UsdcRolesSendNothing r items)
    (atCall : Item.call made inside after ∈ everywhere items)
    (entered : entersToken usdc made = true)
    (caller : F.start.context.caller = sentBy made)
    (cd : F.start.context.calldata = made.message.context.calldata)
    (storage : PlaceCarry.wordsOf usdc F.start.state.world = PlaceCarry.wordsOf usdc made.start) :
    Allowed F r := by
  obtain ⟨pause, deny, mint⟩ := conduct made inside after atCall entered
  have same (k : Nat) : sload usdc F.start.state.world k = sload usdc made.start k := by
    exact congrArg U256.toNat (congrFun storage k.toU256)
  constructor
  · intro sel
    rw [caller, same]
    rw [cd] at sel
    exact pause ((calldataSelector_of_word (n := 0x8456cb59) (by decide) sel).trans (by decide +kernel))
  · intro sel authorized
    unfold Packed.Blacklist.Authorized at authorized
    rw [caller, same] at authorized
    rw [cd] at sel
    have target : BoolFrame.account F = wordAddr (calldataWord made.message.context.calldata 0) := by
      unfold BoolFrame.account
      rw [cd, ← PoolManager.calldataWord_eq, PoolManager.wordAddr_eq_toAddress]
      rfl
    rw [target]
    exact deny ((calldataSelector_of_word (n := 0xf9f92be4) (by decide) sel).trans (by decide +kernel)) authorized
  · intro sel authorized
    unfold Packed.IsMinter at authorized
    rw [caller, same] at authorized
    rw [cd] at sel
    have amount : (BoolFrame.quantity F).toNat = calldataWord made.message.context.calldata 1 := by
      unfold BoolFrame.quantity
      rw [cd]
      exact PoolManager.calldataWord_eq _ 1
    rw [same, amount]
    exact mint ((calldataSelector_of_word (n := 0x40c10f19) (by decide) sel).trans (by decide +kernel)) authorized

end Blanc.V4.Usdc.Trace.Usable
