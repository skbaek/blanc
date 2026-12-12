import Blanc.Chain.BodyStorageCarry
import AxiomAudit

/-! # Axiom audit for carrying storage properties over recorded operations -/

#expect_axioms Blanc.Chain.op_account_settled_cancun [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.body_storage_carry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.block_storage_carry [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.Chain.body_storage_carry_joined [propext, Classical.choice, Quot.sound]
