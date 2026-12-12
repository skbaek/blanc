import Blanc.Lift.Usdc.Impl.GasReturn
import AxiomAudit

#expect_axioms Blanc.Lift.Usdc.Impl.Payment.returnTransfer
  [propext, Classical.choice, Quot.sound]
