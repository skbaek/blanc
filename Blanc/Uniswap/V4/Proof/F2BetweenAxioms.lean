import Blanc.Uniswap.V4.Proof.F2Between
import AxiomAudit

/-! # Two observations and the manager stores between them -/

#expect_axioms Blanc.V4.Proof.manager_rooted_at_reading [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.manager_store_between [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.position_store_between [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.pool_store_between [propext, Classical.choice, Quot.sound]
