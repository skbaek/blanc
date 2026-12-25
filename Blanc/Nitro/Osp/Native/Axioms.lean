import AxiomAudit
import Blanc.NativePilot.Nitro.Proof.FoldCalls
import Blanc.Nitro.Osp.Native.Getters

/-! # Exact axiom audit for the native verifier -/

#expect_axioms Blanc.NativePilot.Nitro.trees_fit
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.NativePilot.Nitro.rejected
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.NativePilot.Nitro.fold_module
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.NativePilot.Nitro.function_fold
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.NativePilot.Nitro.program_back
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.NativePilot.Nitro.program_forth
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.Native.getMachineHash_correct
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.Native.getMachineHash_refuses
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.Native.getStartMachineHash_correct
  [propext, Classical.choice, Quot.sound]
