import Blanc.Composition.Uniswap.V4.Proof.CallTriedCodeFacts
import AxiomAudit

/-! # Exact axiom checks of the code facts over everything the next transaction tried -/

#expect_axioms Blanc.V4.Headline.callsTried_allTried [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Headline.ownCall_tried [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callsTried_before_within [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.attempt_within [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.attempt_within_allTried [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.callHashed_within_allTried [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmCodeHeldIn.of_within [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.PosmCodeRunsIn.of_within [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ManagerCallsBackToUnlocker.of_within [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.ManagerForwardsTo.of_within [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.executionDid_forall [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.landing_rootFacts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.execution_rootFacts [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmCodeHeldIn_allTried [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmCodeRunsIn_allTried [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerCallsBackToUnlocker_allTried [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerForwardsTo_allTried [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmCodeHeldIn_callHashed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.posmCodeRunsIn_callHashed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerCallsBackToUnlocker_callHashed [propext, Classical.choice, Quot.sound]
#expect_axioms Blanc.V4.Proof.managerForwardsTo_callHashed [propext, Classical.choice, Quot.sound]
