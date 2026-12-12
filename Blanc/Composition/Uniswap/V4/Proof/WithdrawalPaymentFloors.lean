import Blanc.Composition.Lift.UniswapV4.PositionManager.GasCallbackContinue

/-! # Gas and depth of the actual withdrawal payment

`TakeCall.transferBounds` (the raw payment's gas and depth against the take's grant) and
`TakeCall.paymentFloors` (a take's grant supplies both requested floors to its payment) live in
`Blanc/Lift/UniswapV4/PositionManager/GasCallbackContinue.lean`, beside `takeCalls`, whose bounded
arm records its payment's floors (`TakePaysFloor`); the take-pair walk derives that record from the
grant with them. -/
