import Blanc.Chain.DelegateOperand
import AxiomAudit

/-! # Exact axiom audit for a DELEGATECALL's code address from its target operand -/

#expect_axioms Blanc.Chain.delegatecall_spawn_codeAddress
  [propext, Classical.choice, Quot.sound]
