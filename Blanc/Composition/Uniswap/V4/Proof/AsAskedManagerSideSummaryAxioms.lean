import Blanc.Composition.Uniswap.V4.Proof.AsAskedManagerSideSummary
import AxiomAudit

/-! # Exact axiom check of the manager's side of an addition or removal -/

#expect_axioms Blanc.V4.Proof.managerSide_core
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.managerSide_adds
  [propext, Classical.choice, Quot.sound]

#expect_axioms Blanc.V4.Proof.managerSide_removes
  [propext, Classical.choice, Quot.sound]

