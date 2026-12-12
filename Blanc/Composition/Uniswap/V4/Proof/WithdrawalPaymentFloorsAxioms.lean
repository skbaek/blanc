import Blanc.Composition.Uniswap.V4.Proof.WithdrawalPaymentFloors
import AxiomAudit

/-! # Axiom checks for gas and depth of the actual withdrawal transfer -/

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.TakeCall.transferBounds
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Lift.UniswapV4.PositionManager.GasCallback.TakeCall.paymentFloors
  [propext, Classical.choice, Quot.sound]
