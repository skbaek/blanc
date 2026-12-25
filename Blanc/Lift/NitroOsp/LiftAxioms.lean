import Blanc.Lift.NitroOsp.Entry.Lift
import Blanc.Lift.NitroOsp.Prover0.Lift
import Blanc.Lift.NitroOsp.Memory.Lift
import Blanc.Lift.NitroOsp.Math.Lift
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
