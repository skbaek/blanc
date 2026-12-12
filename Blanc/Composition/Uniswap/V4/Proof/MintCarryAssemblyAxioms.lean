import Blanc.Composition.Uniswap.V4.Proof.MintCarryAssembly
import AxiomAudit

/-! # Exact axiom checks of route Y's assembly from the walks -/

#expect_axioms Blanc.V4.Proof.ownHashes_posmHashed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.actionRule_of [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintCarryObligations_routeY [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.mintInvCarried_of_walks [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.unmintedEmptyFrom_of_walks [propext, Classical.choice, Quot.sound]
