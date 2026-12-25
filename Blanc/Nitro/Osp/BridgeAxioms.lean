import AxiomAudit
import Blanc.Nitro.Osp.Bridge
import Blanc.Nitro.Osp.Unchanging

/-! # Exact axiom audit for the deployed contracts: the Bridge, and what never changes -/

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
#expect_axioms Blanc.Nitro.deployed_stays_in_place
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.history_only_read
  [propext, Classical.choice, Quot.sound]
