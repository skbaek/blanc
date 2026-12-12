import Blanc.Chain.CodelessCaller
import AxiomAudit

/-! Caller provenance for codeless accounts. -/

#expect_axioms Blanc.Chain.rootVisit_mem [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.root_codeless_caller [propext, Classical.choice, Quot.sound]
