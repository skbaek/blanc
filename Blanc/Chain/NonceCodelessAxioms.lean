import Blanc.Chain.NonceCodeless
import AxiomAudit

/-! Exact axiom checks for creation exclusion and caller provenance. -/

#expect_axioms Blanc.Chain.tried_noCreateAt_of_nonce [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.root_plain_caller_ne [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.topLevel_root_plain_code [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.stepRun_root_plain_code [propext, Classical.choice, Quot.sound]
