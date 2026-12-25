import AxiomAudit
import Blanc.Nitro.Osp.Bridge

/-! # Exact axiom audit for the deployed Bridge and for what its proofs share -/

#expect_axioms Blanc.Nitro.Bridge.isTruthful
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.Bridge.answers
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.Bridge.answers_step
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.Bridge.reply_is_accumulator
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Nitro.Bridge.replies
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Bridge.Proxy.finished
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Bridge.Proxy.finishes
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Bridge.Proxy.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.NitroOsp.Bridge.Impl.lift
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.ReadTree.tried_call
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.NativePilot.Nitro.spine_staticRead
  [propext, Classical.choice, Quot.sound]
