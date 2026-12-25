import Blanc.Lift.EvalTold
import AxiomAudit

/-! # Exact axiom audit for gas-blind evaluation -/

#expect_axioms Blanc.Lift.SFunc.Eval.back
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.lift_sites
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Cert.eval_back
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Cert.eval_forth
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Place.visited
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.ServedAt.of_run
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.staticcall_back
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.staticcall_forth
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.sha256_sound
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.modexp_sound
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.pointEvaluation_sound
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.oracle_sound
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.contract_sound
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.sha256_live
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.modexp_live
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.pointEvaluation_live
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.oracle_live
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.contract_live
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Cert.calleeSound
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Cert.calleeLive
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.SFunc.EvalAll.toEval
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.told_of_precompile
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.CallRule.contract_told
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Cert.eval_told
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Cert.calleeTold
  [propext, Classical.choice, Quot.sound]
