import Blanc.Lift.NitroOsp.Entry.Forth
import Blanc.Lift.NitroOsp.Entry.Lift
import Blanc.Lift.NitroOsp.Prover0.Forth
import Blanc.Lift.NitroOsp.Prover0.Lift
import Blanc.Lift.NitroOsp.Prover0.ValueHash
import Blanc.Lift.NitroOsp.Memory.Forth
import Blanc.Lift.NitroOsp.Memory.Lift
import Blanc.Lift.NitroOsp.Math.Forth
import Blanc.Lift.NitroOsp.Math.Lift
import Blanc.Lift.NitroOsp.HostIo.Forth
import Blanc.Lift.NitroOsp.HostIo.Lift
import AxiomAudit

/-! # Exact axiom audit for the five Nitro one-step-proof lifts -/

#expect_axioms Blanc.Lift.NitroOsp.Entry.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Entry.spine_staticRead
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Prover0.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Prover0.spine_staticRead
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Memory.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Memory.spine_staticRead
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Math.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Math.spine_staticRead
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.HostIo.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.HostIo.spine_staticRead
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Entry.runs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Prover0.runs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Memory.runs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Math.runs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.HostIo.runs
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Prover0.valueHash_eval
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Prover0.valueHash_all
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Prover0.valueHash_run
  [propext, Classical.choice, Quot.sound]
