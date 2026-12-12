import Blanc.Composition.Uniswap.V4.Proof.IsolationRequestOwner
import AxiomAudit

/-! # Exact axiom checks of the request's owner carry -/

#expect_axioms Blanc.V4.Proof.ownerChild [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.modify_ownerFrm [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestKeepsOwnerBefore [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.requestKeepsOwnerAfter [propext, Classical.choice, Quot.sound]
