import Blanc.Composition.Uniswap.V4.Proof.IntegrityManagerSpan
import AxiomAudit

/-!
# The axioms C3a over the withdrawal's block reaches

Each row fails this file's elaboration unless the named proof reaches exactly the axioms listed,
by the pinned Jaune's from-scratch walk (`#expect_axioms`, module `AxiomAudit`). A `sorry`
anywhere under a proof shows here as `sorryAx`. One row per theorem of the span unit (D14, C3).
-/

#expect_axioms Blanc.Chain.CallView.tried_call_site
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.Chain.CallView.mem_everywhere_keeping
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.entryFacts_spine_memPotential
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.frame_triedCallsBackToUnlocker
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.managerCode_now
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.landing_rootCode
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.transactionPrepare_input
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.execution_rootEntry
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.managerCallbackInSpanStatement
  [propext, Classical.choice, Quot.sound]
