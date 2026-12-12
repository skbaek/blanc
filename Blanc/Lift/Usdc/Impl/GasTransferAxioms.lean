import Blanc.Lift.Usdc.Impl.GasTransfer
import AxiomAudit

#expect_axioms Blanc.Lift.Usdc.Impl.Payment.transfer
  [propext, Classical.choice, Quot.sound]
