import Blanc.Lift.PrecompileCall
import AxiomAudit

/-! Axiom checks for static calls to SHA2-256, MODEXP and point evaluation. -/

#expect_axioms Blanc.Chain.sha256_ok [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.modexp_words [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.modexpWord_toNat [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.modexpWordCost_le [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.modexpWordCost_small [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.pointEvaluation_ok_iff [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.pointEvaluationAccepted_parts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.PointEvaluationAccepted.canonical [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.enter_precompile_output [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.staticcall_precompile_of_direct [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Sh.staticcall_step [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Sh.resume_success [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Sh.resume_revert [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.Sh.resume_halt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.precompileNode_effects [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.sha256Node_effects [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.modexpNode_effects [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.pointEvaluationNode_effects [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.PrecompileCallReady.sha256 [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.PrecompileCallReady.modexp [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.PrecompileCallReady.pointEvaluation [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.PrecompileCallReady.sha256_short [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.PrecompileCallReady.modexp_short [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Lift.PrecompileCallReady.pointEvaluation_rejected [propext, Classical.choice, Quot.sound]
