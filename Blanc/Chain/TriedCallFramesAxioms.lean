import Blanc.Chain.TriedCallFrames
import AxiomAudit

/-! # Exact axiom checks of the frame of a tried call (contract-neutral) -/

#expect_axioms Blanc.Chain.transactionStart_rootCodeAt [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.callsFrom_ran [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.frames_eq_ranNodes [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.tried_call_frame_aux [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.CallView.tried_call_frame [propext, Classical.choice, Quot.sound]
