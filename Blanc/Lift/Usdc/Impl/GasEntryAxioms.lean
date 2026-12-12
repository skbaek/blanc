import Blanc.Lift.Usdc.Impl.GasEntry
import AxiomAudit

#expect_axioms Blanc.Lift.Usdc.Impl.Payment.dispatchTransfer
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Usdc.Impl.Payment.entryTransfer
  [propext, Classical.choice, Quot.sound]
