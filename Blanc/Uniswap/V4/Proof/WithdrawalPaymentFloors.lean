import Blanc.Lift.UniswapV4.PositionManager.GasCallbackContinue

/-! # Gas and depth of the actual withdrawal payment -/

namespace Blanc.Lift.UniswapV4.PositionManager.GasCallback

open Jaune Blanc.Chain.CallView
open PoolManager.GasUnlock (TakeTransferBounds)

/-- Read the gas and depth of the raw payment against the grant of the take that made it. -/
theorem TakeCall.transferBounds {ctx : CallContext} {currency selected amount : U256} {w : World}
    {take payment : Call} {items body : List Item} {after : World}
    (observed : TakeCall ctx currency selected amount w take items)
    (found : Item.call payment body after ∈ items) :
    TakeTransferBounds take.message.context currency.toAddress.toU256 take.message.gas 1240 payment := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, _, _, _, recorded⟩, _⟩ := observed
  exact TakeTransferBounds.of_mem recorded found

/-- The grant certified on a funded TAKE_PAIR row supplies both requested floors to that take's
actual raw transfer. -/
theorem TakeCall.paymentFloors {ctx : CallContext} {currency selected amount : U256} {w : World}
    {take payment : Call} {items body : List Item} {after : World} {gas depth : Nat}
    (observed : TakeCall ctx currency selected amount w take items)
    (grant : TakeHasGasDepth gas depth take) (found : Item.call payment body after ∈ items) :
    gas ≤ payment.message.gas ∧ depth ≤ payment.message.context.depthLeft := by
  obtain ⟨grantedGas, grantedDepth⟩ := grant
  obtain ⟨paidGas, paidDepth⟩ := observed.transferBounds found
  have floor : gas ≤ except64th (take.message.gas - 37901) :=
    (le_except64th_inv64 gas).trans (except64th_mono (Nat.le_sub_of_add_le' grantedGas))
  refine ⟨?_, by rw [paidDepth]; omega⟩
  change (if currency.toAddress.toU256 = 0 then except64th (take.message.gas - 37901) + 2300
    else except64th (take.message.gas - 3979)) ≤ payment.message.gas at paidGas
  by_cases native : currency.toAddress.toU256 = 0
  · rw [ite_eq_left native] at paidGas
    exact floor.trans ((Nat.le_add_right _ 2300).trans paidGas)
  · rw [ite_eq_right native] at paidGas
    exact floor.trans ((except64th_mono (Nat.sub_le_sub_left (by decide) _)).trans paidGas)

end Blanc.Lift.UniswapV4.PositionManager.GasCallback
