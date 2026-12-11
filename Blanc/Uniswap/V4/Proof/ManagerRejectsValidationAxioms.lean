import Blanc.Uniswap.V4.Proof.ManagerRejectsValidation
import AxiomAudit

/-! # Exact axiom checks of unit J: the manager rejects `isValidSignature` -/

#expect_axioms Blanc.V4.Proof.managerFrame_rejects_isValidSignature
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.manager_rejects_validation
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.RuleBook.managerFacts_of_callFacts
  [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.v4_manager_facts_of
  [propext, Classical.choice, Quot.sound]
